//! Per-machine controls keep parallel simulations independent. Production uses a zero-sized
//! control whose checks fold away.

#[cfg(not(test))]
pub(crate) use blaze_own::planted::NoPlant as Control;
#[cfg(test)]
pub(crate) type Control = Plant;

/// A bug a control plants.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Plant {
    /// Nothing planted: the code as it is.
    #[cfg(test)]
    Clean,
    /// The decoder's dynamic table evicts one entry too few when an insertion makes room
    /// (hpack/table.rs `Table::insert`): it is off by one against the encoder's.
    EvictOneTooFew,
    /// A WINDOW_UPDATE received for a stream is applied to the stream opened just before it
    /// (conn.rs `Connection::on_window_update`).
    WindowUpdateWrongStream,
}

impl blaze_own::planted::Plants for Plant {}

#[cfg(test)]
impl Default for Plant {
    fn default() -> Self {
        Self::Clean
    }
}
