import ImportedProofs.Secp256k1LiftX.X86_64.FinishReplay
import ImportedProofs.Secp256k1LiftX.X86_64.ExitAccess

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase savedOffset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority)

theorem Invocation.return_from_body {s t : Cpu} {a : Authority} {pastEvents} (h : Invocation s a)
    (ctx : BodyContext s t) (pc : t.rip = s.rip + 0x234#64)
    (past : LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s pastEvents t)
    (frame : ∀ p, ¬(workingStack s).Contains p → ¬(outputRegion s).Contains p →
      t.mem.read p = (pushedMemory s 6).read p) :
    Returned s t (execute leaveCode t) ∧
      LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s
        (pastEvents ++ parentTrace leaveCode t) (execute leaveCode t) := by
  have slot : (returnSlot s).Disjoint (workingStack s) := by
    intro p ⟨atLink, atWork⟩
    have top : (workingStack s).base.toNat + 432 = (s.regs.get .rsp).toNat := by
      change (regionSlice (stackReserve s) 0 384).base.toNat + 432 = _
      rw [stackReserve, stackRegion_slice _ _ _ _ (by decide)]
      exact Crypto.HMACSHA256.frame_base_end _ 432 h.room
    have below := atWork.2
    have above := atLink.1
    change p.toNat < (workingStack s).base.toNat + 384 at below
    change (s.regs.get .rsp).toNat ≤ p.toNat at above
    omega
  have link : t.mem.readSize .q (s.regs.get .rsp) = returnPC s := by
    rw [← saved_return s]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro i fit
    have hit := caller_region_contains_offset (returnSlot s) h.link.extent i fit
    exact frame _ (fun there => slot _ ⟨hit, there⟩) (fun there => h.linkOutput _ ⟨hit, there⟩)
  let saved := regionSlice (stackReserve s) 384 48
  have extent := regionSlice_valid (stackReserve s) 384 48 h.stackRead.extent (by change 432 ≤ 432; decide)
  have savedAddress : saved.base = savedBase s := by
    change (regionSlice (stackReserve s) 384 48).base = _
    rw [stackReserve, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have disjoint : (workingStack s).Disjoint saved :=
    regionSlices_disjoint (stackReserve s) 0 384 384 48 h.stackRead.extent (by decide) (by change 432 ≤ 432; decide)
  have restored (r : Fin 6) : t.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset r)) =
      s.regs.get (savedReg r) := by
    rw [← saved_value s r]
    unfold Mem.readSize
    apply Mem.readN_congr
    intro i fit
    have within : savedOffset r + i < 48 := by
      have row : ∀ j : Fin 6, savedOffset j + 8 ≤ 48 := by decide +kernel
      have octet : i < 8 := fit
      have maxOffset := row r
      omega
    have hit := caller_region_contains_offset saved extent (savedOffset r + i) within
    rw [savedAddress, BitVec.ofNat_add, ← BitVec.add_assoc] at hit
    exact frame _ (fun there => disjoint _ ⟨there, hit⟩) (fun there =>
      h.stackOutput _ ⟨regionSlice_inside (stackReserve s) 384 48 h.stackRead.extent
        (by change 432 ≤ 432; decide) _ hit, there⟩)
  have result := leave_effect s t ctx.live h.returns ctx.stack link restored
  exact ⟨result, h.restrict.run_local_exact past wrapper_checks.2.2.2.2.2.2.2.2.2 pc
    (h.restrict.leave_data ctx) result.live⟩

theorem Invocation.nonsquare_return {s : Cpu} {a : Authority} (h : Invocation s a)
    (tag : recognizedTag (tagByte s)) (reduced : (coordinate s).value < prime)
    (nonsquare : ¬squareMatches (coordinate s).value) :
    ∃ t trace, LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s trace (execute leaveCode t) ∧
      Returned s t (execute leaveCode t) ∧ t.regs.get .rax = 5#64 ∧
      (Crypto.P256.ModMul.X86_64.readLimbs (execute leaveCode t).mem (s.regs.get .rdi)).value =
        Crypto.P256.ModPow.encodeMont prime (coordinate s).value ∧
      (∀ p, ¬(stackReserve s).Contains p → ¬(xOutput s).Contains p →
        (execute leaveCode t).mem.read p = s.mem.read p) := by
  obtain ⟨t, square⟩ := h.compute_square (h.compute_radicand tag reduced)
  obtain ⟨decision, memory, _⟩ := h.test_square square
  obtain ⟨c, path⟩ := decision.trace
  obtain ⟨out, replay⟩ := h.return_from_body decision.context (decision.rejected nonsquare) path
    (fun p stack output => (congrArg (fun m : Mem => m.read p) memory).trans (square.frame p stack
      (fun hit => output (regionSlice_inside (outputRegion s) 0 32 h.outputRead.extent (by change 32 ≤ 96; decide) p hit))))
  refine ⟨_, _, replay, out, decision.status, by rw [out.memory, memory, square.x], ?_⟩
  intro p stack output
  rw [out.memory, memory, square.frame p (fun hit => stack (regionSlice_inside (stackReserve s) 0 384 h.stackRead.extent (by change 384 ≤ 432; decide) p hit)) output]
  apply pushed_outside
  let save := regionSlice (stackReserve s) 384 48
  have extent := regionSlice_valid (stackReserve s) 384 48 h.stackRead.extent (by change 432 ≤ 432; decide)
  have outside : ¬save.Contains p := fun hit => stack
    (regionSlice_inside (stackReserve s) 384 48 h.stackRead.extent (by change 432 ≤ 432; decide) p hit)
  have base : save.base = savedBase s := by
    change (regionSlice (stackReserve s) 384 48).base = _
    rw [stackReserve, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have distance := caller_outside_delta save extent p outside
  rwa [base] at distance

end Discv5.Imported.Secp256k1LiftX.X86_64
