//! Stage A ownership tables used by the flow analyses.

pub use blaze_air::borrow::{
    Block, BorrowAir as Flow, BorrowAirBuilder as FlowBuilder, BorrowKind, Bound, FlowError, Loan,
    LoanRow, Local, Operand, Ops, Origin, Place, PlaceMark, PlaceRow, Point, Proj, Span, Stmt,
    StmtKind, StmtRow, Value,
};
