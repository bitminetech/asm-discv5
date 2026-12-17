import ImportedProofs.Discv5OnPong.Permissions
import ImportedProofs.Discv5OnNodes.Route

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


def InRange (l : Layout) (i : Input) : Op → Prop
  | .body .kind | .body .prepare => field l i.query 2 ≠ 0#64
  | .body .select | .body .activate | .body .known | .body .setLimit
  | .body .increase | .body .extend => indexOf i < 32
  | .body (.advance j) => j < (shape i.query).records
  | _ => True

end Discv5.OnNodes
