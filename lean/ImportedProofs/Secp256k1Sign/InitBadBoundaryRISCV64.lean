import ImportedProofs.Secp256k1Sign.InitBadLaunchRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

open LeanRV64D LeanRV64D.Functions
open Discv5.Zero.RISCV64 (Kept LinuxBoundary)
open Discv5.RISCV64.LinuxRAM (RAMFrame ReadAt)
open Discv5.StoreBE.RISCV64 (codeView)

variable {m n : RegisterMachine}

theorem zero_board (b : Board m) (h : Kept m n) : Board n := by
  cases b
  constructor <;> rw [h.regs _ (by decide)] <;> assumption

theorem zero_exec (q : Addr) (hit : (Zero.RISCV64.code 2091968).Contains q) : executable q := by
  change 2091968 ≤ q.toNat ∧ q.toNat < 2091984 at hit
  change 1048576 ≤ q.toNat ∧ q.toNat < 4194304
  omega

theorem zero_boundary (b : Board m) (r : Resident m)
    (out : Zero.RISCV64.output m = ⟨917680,2096⟩) :
    LinuxBoundary plan.zero ordinary m 2091968 := by
  have low (q : Addr) (h : (Zero.RISCV64.output m).Contains q) : q.toNat < 1048576 := by
    rw [out] at h
    change 917680 ≤ q.toNat ∧ q.toNat < 919776 at h
    omega
  refine ⟨b.user,?_,?_,?_,zero_exec,low,?_,?_,fun _ _ _ _ eq => eq⟩
  · intro t kept
    have board := zero_board b kept
    exact ⟨run_currentlyEnabled_zca t board.misa,(decode board).landing⟩
  · intro t kept frame a w widths aligned span
    have inside (i) (hi : i < w) := (zero_exec _ (span i hi)).2
    have h := inside 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    change a.toNat < 4194304 at h
    apply Discv5.RISCV64.UserRAM.read (zero_board b kept)
      ⟨by omega,by omega⟩ aligned (.inr (.inr rfl))
    intro i hi
    have existsByte := r.retain frame _ (inside i hi)
    let p := a + BitVec.ofNat 64 i
    change t.mem[p.toNat]? = some (t.mem[p.toNat]?.getD 0)
    cases cell : t.mem[p.toNat]? with
    | none => rw [cell] at existsByte; contradiction
    | some _ => rfl
  · intro t kept _ a h
    have lo := low a h
    exact byteWrite (zero_board b kept) ⟨by decide,by omega⟩
  · exact fun a h => Nat.lt_trans (low a h) (by decide : 1048576 < total)
  · intro a q textByte dataByte eq
    have above := (zero_exec _ textByte).1
    have below := low _ dataByte
    change a = q at eq
    exact Nat.not_le_of_lt below (eq ▸ above)

end Discv5.Init.RISCV64.Example
