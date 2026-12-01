//! Witness dependencies in the interactive protocol. Nodes can name objects
//! on either side of a curve cycle. A provider is scheduled after its inputs;
//! the stage tree places no ordering constraint on this graph.

use alloc::{collections::BTreeMap, format};
use core::fmt::Debug;

use ragu_core::{Error, Result};

/// An input to a round-specific honest witness provider.
pub enum Need<K> {
    /// Output of a source, stage or earlier host computation.
    Value(K),
    /// Coins that become available after this zero-based squeeze.
    Squeeze(usize),
}

/// Earliest availability of complete witness objects in provider order.
pub struct Availability<K>(BTreeMap<K, usize>);

impl<K> Default for Availability<K> {
    fn default() -> Self {
        Self(BTreeMap::new())
    }
}

impl<K: Ord + Debug> Availability<K> {
    /// Register the provider of a complete object. An empty input list
    /// makes a protocol input or private randomness available at the start.
    ///
    /// # Errors
    /// Refuses missing dependencies, forward edges, cycles or two providers.
    pub fn provide(
        &mut self,
        key: K,
        dependencies: impl IntoIterator<Item = Need<K>>,
    ) -> Result<()> {
        let mut at = 0;
        for dependency in dependencies {
            let ready = match dependency {
                Need::Value(key) => *self.0.get(&key).ok_or_else(|| {
                    Error::Initialization(
                        format!("witness provider needs unavailable {key:?}").into(),
                    )
                })?,
                Need::Squeeze(index) => index
                    .checked_add(1)
                    .ok_or_else(|| Error::Initialization("invalid squeeze position".into()))?,
            };
            at = at.max(ready);
        }
        if self.0.contains_key(&key) {
            return Err(Error::Initialization(
                format!("duplicate witness provider for {key:?}").into(),
            ));
        }
        self.0.insert(key, at);
        Ok(())
    }

    /// Require that the complete message can be emitted before this squeeze.
    ///
    /// # Errors
    /// Rejects absent providers and dependencies on this squeeze or later ones.
    pub fn before(&self, key: &K, round: usize) -> Result<()> {
        if self.0.get(key).is_some_and(|&at| at <= round) {
            return Ok(());
        }
        Err(Error::Initialization(
            format!("witness {key:?} unavailable before squeeze {round}").into(),
        ))
    }
}
