import ImportedProofs.Secp256k1ECDH.RISCV64.Prepare

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Access Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants observations scalar)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Secp256k1PublicKey (validScalar)

private def save (r : Crypto.RISCV64.Reg) (n : Addr) : Op :=
  scalar (.store .double r 2 n) 2

private theorem keep {s : CPU} {off : Addr}
    (r : Crypto.RISCV64.Reg) (n : Addr)
    (h : (Access.write (s.reg 2 + off) .double).permitted s.mem = true) :
    let t := (save r n).step s
    (Access.write (t.reg 2 + off) .double).permitted t.mem = true := by
  have same : ((save r n).step s).reg 2 = s.reg 2 := rfl
  simp only [same, Access.permitted, Arm64.Memory.canWrite,
    allPerm_eq_of_perm ((save r n).permissions s)] at *
  exact h

theorem setup_allowed (s : CPU) (w : ∀ i : Nat, i < 4 →
    (Access.write (s.reg 2 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    DataGrants setupOps s := by
  have step (r : Crypto.RISCV64.Reg) (n : Addr) (u : CPU)
      (access : (Access.write (u.reg 2 + n) .double).permitted u.mem = true) :
      (((save r n).accesses u).drop 1).all (Access.permitted u.mem) = true := by
    change ((Access.write (u.reg 2 + n) .double).permitted u.mem && true) = true
    rw [access]; rfl
  refine ⟨step 14 0 s (w 0 (by decide)), step 15 8 _ (keep 14 0 (w 1 (by decide))),
    step 16 16 _ (keep 15 8 (keep 14 0 (w 2 (by decide)))),
    step 17 24 _ (keep 16 16 (keep 15 8 (keep 14 0 (w 3 (by decide))))), ?_⟩
  repeat' constructor

theorem Entry.prepare {s t : CPU} {events : List (List Access)} (h : Entry s)
    (trace : ValidationTrace s t events) (text : Text s.pc instructions s)
    (peer : (peerPoint s).isSome = true) (valid : validScalar (scalarWords s).value) :
    Replay (part (s.pc + 0x1ba#64) setupBytes) t (observations setupOps t) (mulEntry t) ∧
      (observations setupOps t).length = 8 ∧ MulCall s.pc t (mulEntry t) := by
  obtain ⟨pc, state⟩ := trace.accepted peer valid
  obtain ⟨u, _, path, _, mem⟩ := trace.peerFrame
  have bodyText : Text s.pc instructions t := by
    have kept := text.kept path
    refine ⟨by rw [mem]; exact kept.loaded, kept.executable.align, ?_⟩
    rw [mem]; exact kept.executable.executable
  apply prepare_replay pc bodyText
  apply setup_allowed
  intro i fit
  have addr : (stack s).base + BitVec.ofNat 64 (992 + 8 * i) = t.reg 2 + BitVec.ofNat 64 (8 * i) := by
    rw [state.sp, BitVec.ofNat_add]
    unfold stack Crypto.HMACSHA256.stackRegion
    bv_omega
  rw [mem, ← addr]
  exact path.keeps_access _ (h.stackWrite.window _ (by omega) (by change 992 + 8 * i + 8 ≤ 1392; omega))

end Discv5.Imported.Secp256k1ECDH.RISCV64
