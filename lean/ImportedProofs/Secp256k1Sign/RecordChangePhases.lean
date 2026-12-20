import ImportedProofs.Secp256k1Sign.RecordChangeControl

namespace Discv5.RecordChange

def prefixBlocks (endpoint : Bool) : List Block :=
  [.enter,.call .save,.select] ++
    (if endpoint then [.endpoint,.call .endpoint,.join] else [.entry,.call .entry]) ++ [.check]

def signingBlocks : List Block := [.increment,.build,.call .build,.status]
def publishBlocks : List Block := [.emit,.call .emit,.done]
def rollbackBlocks : List Block := [.restore,.call .restore]

def suffixBlocks : Result → List Block
  | .full => rollbackBlocks
  | .failed => signingBlocks ++ [.decrement] ++ rollbackBlocks
  | .published => signingBlocks ++ publishBlocks

end Discv5.RecordChange

namespace Discv5.RecordBuild.Change

open Discv5.RecordChange (Block Result path prefixBlocks suffixBlocks)

theorem phase_order (ep : Bool) (r : Result) :
    path ep r = prefixBlocks ep ++ suffixBlocks r ++ [.exit] := by
  cases ep <;> cases r <;> rfl

end Discv5.RecordBuild.Change
