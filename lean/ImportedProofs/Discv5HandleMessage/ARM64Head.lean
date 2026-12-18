import Proofs.Discv5HandleMessageARM64Dispatch
import ImportedProofs.Discv5HandleMessage.Ready

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

def headTrace (base : Address) (l : Layout) :=
  plainTrace base ++ (countTrace base (l.plaintext.base + 16#64) ++ shortBodyTrace base)

def headState (base : Address) (n : Nat) (s : State) :=
  let u := plainState base s
  let t := countState base (BitVec.ofNat 64 n) u
  shortBodyState base (BitVec.ofNat 64 n) t

theorem head_run (entry : SaveEntry initial) (cur : Cursor initial 7 s)
    (arg : s.readReg64 (.gpr 0) = l.scratch.base)
    (h : Incoming l s.mem plaintext offset)
    (grant : s.mem.canRead (l.plaintext.base + 16#64) 8 = true) :
    Replay initial.pc (continuation initial) s (headTrace initial.pc l)
      (headState initial.pc plaintext.size s) ∧
    Cursor initial (if plaintext.size < 2 then 82 else 13) (headState initial.pc plaintext.size s) := by
  have narrow := h.bounds
  have dest : shortBodyTarget (BitVec.ofNat 64 plaintext.size) = (if plaintext.size < 2 then 82 else 13) := by
    simp only [shortBodyTarget,shortBodyJump,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show plaintext.size < 2^64 by omega)]
  have len := h.header.1
  obtain ⟨a,u⟩ := plain_run entry cur
  have addr : s.readReg64 (.gpr 0) + 5472 + 16#64 = l.plaintext.base + 16#64 := by rw [arg]; rfl
  obtain ⟨b,t⟩ := count_run entry u addr len grant
  obtain ⟨c,endAt⟩ := shortBody_run (v := BitVec.ofNat 64 plaintext.size) entry t rfl
  rw [dest] at endAt
  exact ⟨a.append (b.append c),endAt⟩

end Discv5.HandleMessage.ARM64
