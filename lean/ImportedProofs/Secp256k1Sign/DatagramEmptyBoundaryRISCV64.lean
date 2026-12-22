import ImportedProofs.Secp256k1Sign.DatagramEmptyCodeRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

open Discv5.RISCV64.UserRAM (Resident unmasked mode byteWrite requestRead)
open Discv5.Copy.RISCV64 (Kept LinuxBoundary Placement)
open Discv5.Baseline (Address)

def placement : Placement := ⟨id,executable,writable,ordinary,ordinary⟩

variable {m n : RegisterMachine}

theorem copy_board (b : Board m) (h : Kept m n) : Board n := by
  cases b
  constructor <;> rw [h.protectedRegisters _ (by decide)] <;> assumption

theorem copy_text (q : Addr) (hit : (Copy.RISCV64.codeRegion 0x41120).Contains q) :
    executable q := by
  change 0x41120 ≤ q.toNat ∧ q.toNat < 0x41120 + 20 at hit
  unfold executable
  omega

theorem ordinary_text {q : Addr} (h : executable q) : ordinary q :=
  lt_trans h.2 (by decide)

theorem copy_boundary (b : Board m) (r : Resident m) {src dst : Discv5.Baseline.Region}
    (read : ∀ a, src.Contains a → ordinary a)
    (write : ∀ a, dst.Contains a → writable a)
    (separate : src.Disjoint dst) :
    LinuxBoundary placement m (Copy.RISCV64.codeRegion 0x41120) src dst := by
  refine ⟨b.user,?_,?_,?_,?_,?_,read,?_,copy_text,write,
    fun _ h => ordinary_text (copy_text _ h),read,fun _ h => (write _ h).1,?_,?_,
    fun _ _ _ _ eq => eq⟩
  · intro t kept
    have board := copy_board b kept
    exact ⟨run_currentlyEnabled_zca t board.misa,(Discv5.RISCV64.UserRAM.decode board).landing⟩
  · intro t kept frame a w widths span aligned
    rcases widths with rfl|rfl
    all_goals
      exact requestRead (copy_board b kept) (r.retain frame) (by decide) (by decide)
        aligned (.inr (.inr rfl)) (fun j hj => ordinary_text (copy_text _ (span j hj)))
  · intro t kept frame a h
    apply requestRead (copy_board b kept) (r.retain frame) (by decide) (by decide)
      (Nat.mod_one a.toNat) (.inl rfl)
    intro i hi
    have eq : i = 0 := by omega
    subst i
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact read a h
  · intro t kept _ a _
    exact unmasked (copy_board b kept) a _ (.inl rfl)
  · intro t kept _
    have board := copy_board b kept
    exact ⟨_,_,board.status,rfl,mode board⟩
  · intro t kept _ a h
    have lo : a.toNat < 4194304 := (write a h).1
    exact byteWrite (copy_board b kept) ⟨by decide,by omega⟩
  · intro a q textByte dataByte eq
    change a = q at eq
    subst a
    exact (write _ dataByte).2 (copy_text _ textByte)
  · intro a q first last eq
    change a = q at eq
    exact separate q (eq ▸ first) last

end Discv5.OnDatagram.RISCV64.Example
