import Proofs.Discv5ShellReceiveMacOSArm64Timebase
import Proofs.Discv5ShellReceiveMacOSArm64Copyout
import Proofs.Discv5ShellReceiveMacOSArm64ClockRoute

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

theorem readable_word {m : Memory} {p : Address} {n : Nat}
    (valid : m.canRead p n = true) (a : Address) (w : BitVec 32) :
    (m.write32 a w).canRead p n = true := by
  have byte {mem : Memory} (read : mem.canRead p n = true) (q : Address) (b : BitVec 8) :
      (mem.write8 q b).canRead p n = true :=
    Discv5.Bucket.ARM64.write_bytes_preserves_read mem q p [b] n read
  unfold Memory.write32
  exact byte (byte (byte (byte valid _ _) _ _) _ _) _ _

theorem WritableSpan.subspan {base p : Address} {width : Nat} (space : WritableSpan base p width)
    (off len : Nat) (within : off + len ≤ width) :
    WritableSpan base (p + BitVec.ofNat 64 off) len := by
  intro i h
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact space (off+i) (by omega)

theorem timebase_frame {base stop event : Address} {s : State} {exports : String → Address}
    {process : ProcessView} (params : ClockInputs) (abi : ABICompletion)
    (grants : ErrorLoans base stop exports process s.sp event s.mem)
    (space : WritableSpan base (s.sp + 216) 8) :
    let u := returnedTimebase base exports s params abi
    ErrorLoans base stop exports process s.sp event u.mem ∧
      ∀ p n, s.mem.canRead p n = true → u.mem.canRead p n = true := by
  have low : WritableSpan base (s.sp + 216) 4 :=
    fun i hi => space i (by omega)
  have high : WritableSpan base (s.sp + 216 + 4) 4 := space.subspan 4 4 (by decide)
  refine ⟨(grants.word low params.numerator).word high params.denominator, ?_⟩
  intro p n h
  exact readable_word (readable_word h _ _) _ _

end Discv5.ShellReceive.MacOS.ARM64
