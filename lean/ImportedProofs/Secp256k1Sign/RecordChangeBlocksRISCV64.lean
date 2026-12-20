import ImportedProofs.Secp256k1Sign.RecordChangeControl
import ImportedProofs.Secp256k1Sign.RecordChangeTraceRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.LogDistance.RISCV64 (Site)
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

def offset : Block → Nat
  | .enter => 0
  | .select => 60
  | .endpoint => 70
  | .join => 80
  | .entry => 82
  | .check => 100
  | .increment => 102
  | .build => 112
  | .status => 118
  | .emit => 120
  | .done => 126
  | .decrement => 128
  | .restore => 138
  | .exit => 152
  | .call c => site c

def block : Block → List Site
  | .enter => Segment.enter.code
  | .select => Segment.select.code
  | .endpoint => Segment.endpoint.code
  | .join => Segment.join.code
  | .entry => Segment.entry.code
  | .check => Segment.check.code
  | .increment => Segment.increment.code
  | .build => Segment.build.code
  | .status => Segment.status.code
  | .emit => Segment.emit.code
  | .done => Segment.done.code
  | .decrement => Segment.decrement.code
  | .restore => Segment.restore.code
  | .exit => Segment.exit.code
  | .call c => [callSite c]

def localSteps (endpoint : Bool) (r : Result) :=
  ((path endpoint r).flatMap block).length

theorem path_bound (endpoint : Bool) (r : Result) :
    localSteps endpoint r ≤ 62 := by
  cases endpoint <;> cases r <;> decide +kernel

theorem layout_exact : order.flatMap block = sites := by rfl

theorem first_site (b : Block) : (block b).head?.map (·.offset) = some (offset b) := by
  cases b <;> first | rfl | rename_i e; cases e <;> rfl

end Discv5.RecordChange.RISCV64
