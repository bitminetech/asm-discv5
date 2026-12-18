import Proofs.Discv5HandleMessageX86_64Dispatch
import ImportedProofs.Discv5HandleMessage.Ready
import ImportedProofs.Discv5PacketEncode.X86_64WordFrame

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

def headTrace (base : Address) (l : Layout) :=
  plainTrace base ++ (countTrace base (l.plaintext.base + 16#64) ++ shortBodyTrace base)

def headState (base : Address) (n : Nat) (s : Cpu) :=
  let u := plainState base s
  let t := countState base (BitVec.ofNat 64 n) u
  shortBodyState base (BitVec.ofNat 64 n) t

theorem head_run (entry : SaveEntry initial) (cur : Cursor initial 7 s)
    (arg : s.regs.rdi = l.scratch.base)
    (h : Incoming l (byteView s.mem) plaintext offset)
    (valid : canonical (sitePC initial.rip 71) = true) :
    Replay initial.rip (continuation initial) s (headTrace initial.rip l)
      (headState initial.rip plaintext.size s) ∧
    Cursor initial (if plaintext.size < 2 then 71 else 12) (headState initial.rip plaintext.size s) := by
  have narrow := h.bounds
  have dest : shortBodyTarget (BitVec.ofNat 64 plaintext.size) = (if plaintext.size < 2 then 71 else 12) := by
    simp only [shortBodyTarget,shortBodyJump,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show plaintext.size < 2^64 by omega)]
  have len := h.header.1
  rw [← byteView_read64] at len
  obtain ⟨a,u⟩ := plain_run entry cur
  have addr : s.regs.rdi + 5472 + 16#64 = l.plaintext.base + 16#64 := by rw [arg]; rfl
  obtain ⟨b,t⟩ := count_run entry u addr len
  obtain ⟨c,endAt⟩ := shortBody_run (v := BitVec.ofNat 64 plaintext.size) entry t rfl valid
  rw [dest] at endAt
  exact ⟨a.append (b.append c),endAt⟩

end Discv5.HandleMessage.X86_64
