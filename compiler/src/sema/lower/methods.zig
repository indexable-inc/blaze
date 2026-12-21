pub const importedOwner = @import("methods/resolve_method/mod.zig").importedOwner;
pub const PathMember = @import("methods/resolve_method/mod.zig").PathMember;
pub const stdPathMember = @import("methods/resolve_method/mod.zig").stdPathMember;
pub const pathSeparator = @import("methods/resolve_method/mod.zig").pathSeparator;
pub const explicitStdOwner = @import("methods/resolve_method/mod.zig").explicitStdOwner;
pub const scopedOwner = @import("methods/resolve_method/mod.zig").scopedOwner;
pub const associatedOwner = @import("methods/resolve_method/mod.zig").associatedOwner;
pub const receiverItem = @import("methods/resolve_method/mod.zig").receiverItem;
pub const instantiatedOwner = @import("methods/resolve_method/mod.zig").instantiatedOwner;
pub const concreteOwner = @import("methods/resolve_method/mod.zig").concreteOwner;
pub const blanketMethod = @import("methods/resolve_method/mod.zig").blanketMethod;
pub const selectMethod = @import("methods/resolve_method/mod.zig").selectMethod;
pub const lookupReceiverMethod = @import("methods/resolve_method/mod.zig").lookupReceiverMethod;
pub const libraryMethod = @import("methods/resolve_method/mod.zig").libraryMethod;
pub const lookupRefBlanketMethod = @import("methods/resolve_method/mod.zig").lookupRefBlanketMethod;
pub const matchesBlanketBound = @import("methods/resolve_method/mod.zig").matchesBlanketBound;
pub const lookupBlanketDefault = @import("methods/resolve_method/mod.zig").lookupBlanketDefault;
pub const lookupDotMethod = @import("methods/resolve_method/mod.zig").lookupDotMethod;
pub const lookupTraitMethod = @import("methods/resolve_method/mod.zig").lookupTraitMethod;
pub const traitMethodOrDefault = @import("methods/resolve_method/mod.zig").traitMethodOrDefault;
pub const takesReceiver = @import("methods/resolve_method/mod.zig").takesReceiver;
pub const PathMethod = @import("methods/resolve_method/mod.zig").PathMethod;
pub const builtinImplMethod = @import("methods/resolve_method/mod.zig").builtinImplMethod;
pub const PathCall = @import("methods/resolve_method/mod.zig").PathCall;
pub const matchesPathCall = @import("methods/resolve_method/mod.zig").matchesPathCall;
pub const boundPathMethod = @import("methods/resolve_method/mod.zig").boundPathMethod;
pub const pathMethod = @import("methods/resolve_method/mod.zig").pathMethod;
pub const associatedPathMethod = @import("methods/resolve_method/mod.zig").associatedPathMethod;

pub const spreadHighBit = @import("methods/integer.zig").spreadHighBit;
pub const integerLog = @import("methods/integer.zig").integerLog;
pub const swapLimb = @import("methods/integer.zig").swapLimb;
pub const integerMethod = @import("methods/integer.zig").integerMethod;

pub const sequenceContains = @import("methods/sequence.zig").sequenceContains;
pub const TrimPattern = @import("methods/sequence.zig").TrimPattern;
pub const trimPattern = @import("methods/sequence.zig").trimPattern;
pub const sequenceEq = @import("methods/sequence.zig").sequenceEq;

pub const newVec = @import("methods/vec.zig").newVec;
pub const newDeque = @import("methods/vec.zig").newDeque;
pub const refinesVecElem = @import("methods/vec.zig").refinesVecElem;
pub const inferVecReceiver = @import("methods/vec.zig").inferVecReceiver;
pub const truncateVec = @import("methods/vec.zig").truncateVec;
pub const resizeVec = @import("methods/vec.zig").resizeVec;
pub const FillSource = @import("methods/vec.zig").FillSource;
pub const fillRange = @import("methods/vec.zig").fillRange;
pub const changeVecCapacity = @import("methods/vec.zig").changeVecCapacity;
pub const reserveVec = @import("methods/vec.zig").reserveVec;
pub const isDeque = @import("methods/vec.zig").isDeque;
pub const dequeIndex = @import("methods/vec.zig").dequeIndex;
pub const dequePtr = @import("methods/vec.zig").dequePtr;
pub const pushDeque = @import("methods/vec.zig").pushDeque;
pub const dequeMethod = @import("methods/vec.zig").dequeMethod;

pub const pushVec = @import("methods/buffer.zig").pushVec;
pub const pushChar = @import("methods/buffer.zig").pushChar;
pub const charBytes = @import("methods/buffer.zig").charBytes;

pub const dequeSlices = @import("methods/vec.zig").dequeSlices;

pub const transformBytes = @import("methods/buffer.zig").transformBytes;
pub const replaceVecRange = @import("methods/buffer.zig").replaceVecRange;
pub const moveBytes = @import("methods/buffer.zig").moveBytes;
pub const copyBuffer = @import("methods/buffer.zig").copyBuffer;
pub const joinStrings = @import("methods/buffer.zig").joinStrings;
pub const extendVec = @import("methods/buffer.zig").extendVec;
pub const moveBuffer = @import("methods/buffer.zig").moveBuffer;
pub const ElementTransfer = @import("methods/buffer.zig").ElementTransfer;
pub const extendBuffer = @import("methods/buffer.zig").extendBuffer;
pub const transferElements = @import("methods/buffer.zig").transferElements;
pub const lossyUtf8 = @import("methods/buffer.zig").lossyUtf8;
pub const makeCow = @import("methods/buffer.zig").makeCow;
pub const cowOwnedType = @import("methods/buffer.zig").cowOwnedType;
pub const cowOwned = @import("methods/buffer.zig").cowOwned;
pub const referenceValue = @import("methods/buffer.zig").referenceValue;
pub const borrowBuffer = @import("methods/buffer.zig").borrowBuffer;
pub const mutableSliceRef = @import("methods/buffer.zig").mutableSliceRef;
pub const coerceToByteSlice = @import("methods/buffer.zig").coerceToByteSlice;

pub const overloadedDeref = @import("methods/deref.zig").overloadedDeref;
pub const derefPlace = @import("methods/deref.zig").derefPlace;
pub const pointerDerefView = @import("methods/deref.zig").pointerDerefView;
pub const derefPayload = @import("methods/deref.zig").derefPayload;
pub const loadThroughRefs = @import("methods/deref.zig").loadThroughRefs;

pub const orderedKey = @import("methods/ordering.zig").orderedKey;
pub const KeyOrder = @import("methods/ordering.zig").KeyOrder;
pub const selectExtremum = @import("methods/ordering.zig").selectExtremum;
pub const emitGenericLt = @import("methods/ordering.zig").emitGenericLt;
pub const orderingCode = @import("methods/ordering.zig").orderingCode;
pub const orderingValue = @import("methods/ordering.zig").orderingValue;
pub const compareValues = @import("methods/ordering.zig").compareValues;
pub const compareKeys = @import("methods/ordering.zig").compareKeys;
pub const compareKeyFields = @import("methods/ordering.zig").compareKeyFields;
pub const Compaction = @import("methods/ordering.zig").Compaction;
pub const compactSequence = @import("methods/ordering.zig").compactSequence;
pub const SequenceComparison = @import("methods/ordering.zig").SequenceComparison;
pub const insertionSort = @import("methods/ordering.zig").insertionSort;
pub const Search = @import("methods/ordering.zig").Search;
pub const searchSorted = @import("methods/ordering.zig").searchSorted;

pub const expandF32 = @import("methods/num_char.zig").expandF32;
pub const packF32 = @import("methods/num_char.zig").packF32;
pub const floatExtrema = @import("methods/num_char.zig").floatExtrema;
pub const FpCategory = @import("methods/num_char.zig").FpCategory;
pub const floatBitsType = @import("methods/num_char.zig").floatBitsType;
pub const floatQueryType = @import("methods/num_char.zig").floatQueryType;
pub const FloatMethod = @import("methods/num_char.zig").FloatMethod;
pub const floatMethod = @import("methods/num_char.zig").floatMethod;
pub const tryIntoArray = @import("methods/num_char.zig").tryIntoArray;
pub const scalarOption = @import("methods/num_char.zig").scalarOption;
pub const CharProperty = @import("methods/num_char.zig").CharProperty;
pub const charProperty = @import("methods/num_char.zig").charProperty;
pub const AsciiMethod = @import("methods/num_char.zig").AsciiMethod;
pub const scalarRange = @import("methods/num_char.zig").scalarRange;
pub const asciiCase = @import("methods/num_char.zig").asciiCase;
pub const charOrByteMethod = @import("methods/num_char.zig").charOrByteMethod;

pub const mapInputHint = @import("methods/option_result.zig").mapInputHint;

pub const hashState = @import("methods/hash_format.zig").hashState;

pub const lowerMethodCall = @import("methods/deref.zig").lowerMethodCall;
pub const derefMethod = @import("methods/deref.zig").derefMethod;
pub const projectDeref = @import("methods/deref.zig").projectDeref;
pub const needsMutableTarget = @import("methods/deref.zig").needsMutableTarget;
pub const callRefBlanket = @import("methods/deref.zig").callRefBlanket;

pub const dispatchMethod = @import("methods/dispatch.zig").dispatchMethod;

pub const lowerUnwrapOr = @import("methods/option_result.zig").lowerUnwrapOr;
pub const OptionBinary = @import("methods/option_result.zig").OptionBinary;
pub const dropOptionPayloadIf = @import("methods/option_result.zig").dropOptionPayloadIf;
pub const lowerOptionBinary = @import("methods/option_result.zig").lowerOptionBinary;
pub const ConditionalPayload = @import("methods/option_result.zig").ConditionalPayload;
pub const lowerConditionalOption = @import("methods/option_result.zig").lowerConditionalOption;
pub const lowerPayloadMapOr = @import("methods/option_result.zig").lowerPayloadMapOr;
pub const lowerOptionAndThen = @import("methods/option_result.zig").lowerOptionAndThen;
pub const ResultOp = @import("methods/option_result.zig").ResultOp;
pub const lowerResultMap = @import("methods/option_result.zig").lowerResultMap;

pub const fieldOwner = @import("methods/resolve_method/mod.zig").fieldOwner;

test {
    _ = @import("swarm2_tests.zig");
    _ = @import("swarm21c_tests.zig");
}
