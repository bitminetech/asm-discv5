import ImportedProofs.Secp256k1Verify.RISCV64.PrepareEffects
import ImportedProofs.Secp256k1Verify.RISCV64.PointGeometry
import ImportedProofs.Secp256k1Verify.RISCV64.RangeGrants
import ImportedProofs.Secp256k1PointAffine.RISCV64.Active

namespace Discv5.Imported.Secp256k1Verify.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Replay checkFragment)
open Crypto.X25519.Invert.RISCV64 (observations execute copyPrefix DataGrants CopyResult copy_prefix Op transfer dataGrants_append scalar)
open Crypto.P256.ModPow.RISCV64 (Readable Writable run)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.replay Writable.replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

private theorem permit (p : Addr) (m : Arm64.Memory) (aligned : p.toNat % 8 = 0)
    (read : m.canRead p 8 = true) : (Access.read p .double).permitted m = true := by
  simp [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, read]

private theorem permit_write (p : Addr) (m : Arm64.Memory) (aligned : p.toNat % 8 = 0)
    (write : m.canWrite p 8 = true) : (Access.write p .double).permitted m = true := by
  simp [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, write]

private theorem transfer_grants (s : CPU) (src dst : Reg) (readOff writeOff loadBytes storeBytes : Nat)
    (dstKept : dst ≠ 5#5)
    (read : (Access.read (s.reg src + BitVec.ofNat 64 readOff) .double).permitted s.mem = true)
    (write : (Access.write (s.reg dst + BitVec.ofNat 64 writeOff) .double).permitted s.mem = true) :
    DataGrants (transfer src dst readOff writeOff loadBytes storeBytes) s := by
  let loaded := (s.advance loadBytes).put 5#5 (s.mem.read64 (s.reg src + BitVec.ofNat 64 readOff))
  have dstSame : loaded.reg dst = s.reg dst := by
    change ((s.advance loadBytes).put 5#5 (s.mem.read64 (s.reg src + BitVec.ofNat 64 readOff))).reg dst = _
    by_cases zero : dst = 0#5
    · subst dst; rfl
    · simp [Crypto.RISCV64.reg_put, dstKept, zero]
  have extended : (Access.write (loaded.reg dst + BitVec.ofNat 64 writeOff) .double).permitted loaded.mem = true := by
    rw [dstSame]
    exact write
  change ((_ && true) = true) ∧ ((_ && true) = true) ∧ True
  simp only [Bool.and_true]
  exact ⟨read, extended, trivial⟩

private theorem copy_grants (s : CPU) (src dst : Reg) (fromOff toOff loadBytes storeBytes n : Nat)
    (srcKept : src ≠ 5#5) (dstKept : dst ≠ 5#5)
    (readAligned : ∀ i < n, (s.reg src + BitVec.ofNat 64 (fromOff + 8 * i)).toNat % 8 = 0)
    (writeAligned : ∀ i < n, (s.reg dst + BitVec.ofNat 64 (toOff + 8 * i)).toNat % 8 = 0)
    (read : ∀ i < n, s.mem.canRead (s.reg src + BitVec.ofNat 64 (fromOff + 8 * i)) 8 = true)
    (write : ∀ i < n, s.mem.canWrite (s.reg dst + BitVec.ofNat 64 (toOff + 8 * i)) 8 = true)
    (separate : ∀ i < n, ∀ j : Fin 8, 8 * n ≤
      ((s.reg src + BitVec.ofNat 64 (fromOff + 8 * i) + BitVec.ofNat 64 j.val) - (s.reg dst + BitVec.ofNat 64 toOff)).toNat) :
    DataGrants (copyPrefix src dst fromOff toOff loadBytes storeBytes n) s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    let cur := execute (copyPrefix src dst fromOff toOff loadBytes storeBytes n) s
    have separate' (i : Nat) (h : i < n) (j : Fin 8) := Nat.le_trans (by omega : 8 * n ≤ 8 * (n + 1)) (separate i (by omega) j)
    have earlier := ih (fun i h => readAligned i (by omega)) (fun i h => writeAligned i (by omega))
      (fun i h => read i (by omega)) (fun i h => write i (by omega)) separate'
    have shape := copy_prefix s src dst fromOff toOff loadBytes storeBytes n srcKept dstKept separate'
    simp only [copyPrefix, dataGrants_append]
    refine ⟨earlier, transfer_grants cur src dst _ _ _ _ dstKept ?_ ?_⟩
    · rw [shape.regs src srcKept]
      apply permit _ _ (readAligned n (by omega))
      rw [shape.memory]
      exact writeWords_canRead _ _ _ _ _ _ (read n (by omega))
    · rw [shape.regs dst dstKept]
      apply permit_write _ _ (writeAligned n (by omega))
      rw [shape.memory, writeWords_canWrite]
      exact write n (by omega)

theorem Entry.image_copy_resources {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (past : Replay (images s.pc) s pre u)
    (src : Reg) (imageOff fromOff toOff loadWidth storeWidth n : Nat)
    (sp : u.reg 2 = s.reg 2 - 944#64) (srcEq : u.reg src = s.pc + BitVec.ofNat 64 imageOff)
    (srcKept : src ≠ 5#5) (sourceAlign : (imageOff + fromOff) % 8 = 0) (destAlign : toOff % 8 = 0)
    (sourceFit : imageOff + fromOff + 8 * n ≤ 0x1988) (destFit : toOff + 8 * n ≤ 944) :
    DataGrants (copyPrefix src 2 fromOff toOff loadWidth storeWidth n) u ∧
      CopyResult u (execute (copyPrefix src 2 fromOff toOff loadWidth storeWidth n) u) src 2 fromOff toOff n := by
  have stackAddr (off : Nat) : u.reg 2 + BitVec.ofNat 64 off = (stack s).base + BitVec.ofNat 64 (992 + off) := by
    rw [sp, BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    change s.reg 2 - 944#64 = s.reg 2 - 1936#64 + 992#64
    bv_omega
  have imageAddr (i : Nat) :
      u.reg src + BitVec.ofNat 64 (fromOff + 8 * i) = (linked s).base + BitVec.ofNat 64 (imageOff + (fromOff + 8 * i)) := by
    simp only [srcEq, linked, BitVec.ofNat_add, BitVec.add_assoc]
  have apart : ∀ i < n, ∀ j : Fin 8, 8 * n ≤
      ((u.reg src + BitVec.ofNat 64 (fromOff + 8 * i) + BitVec.ofNat 64 j.val) -
        (u.reg 2 + BitVec.ofNat 64 toOff)).toNat := by
    intro i hi j
    have fit : 992 + toOff + 8 * n ≤ (stack s).bytes := by change _ ≤ 1936; omega
    rw [stackAddr, imageAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_outside_delta (regionSlice (stack s) (992 + toOff) (8 * n))
      (regionSlice_valid _ _ _ h.stackRead.extent fit)
    intro hit
    apply h.stackImage _ ⟨regionSlice_inside _ _ _ h.stackRead.extent fit _ hit, ?_⟩
    exact caller_region_contains_offset _ h.imageRead.extent _
      (by change imageOff + (fromOff + 8 * i) + j.val < 0x1988; have := j.isLt; omega)
  have srcPerm (i : Nat) (hi : i < n) :
      (Access.read (u.reg src + BitVec.ofNat 64 (fromOff + 8 * i)) .double).permitted u.mem = true := by
    rw [imageAddr]
    exact (Readable.replay h.imageRead past).window _ (by omega)
      (by change imageOff + (fromOff + 8 * i) + 8 ≤ 0x1988; omega)
  have dstPerm (i : Nat) (hi : i < n) :
      (Access.write (u.reg 2 + BitVec.ofNat 64 (toOff + 8 * i)) .double).permitted u.mem = true := by
    rw [stackAddr]
    exact (Writable.replay h.stackWrite past).window _ (by omega)
      (by change 992 + (toOff + 8 * i) + 8 ≤ 1936; omega)
  have rb (i : Nat) (hi : i < n) := srcPerm i hi
  have wb (i : Nat) (hi : i < n) := dstPerm i hi
  simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Bool.and_eq_true, beq_iff_eq] at rb wb
  exact ⟨copy_grants u src 2 fromOff toOff loadWidth storeWidth n srcKept (by decide)
    (fun i hi => (rb i hi).1) (fun i hi => (wb i hi).1)
    (fun i hi => (rb i hi).2) (fun i hi => (wb i hi).2) apart,
    copy_prefix u src 2 fromOff toOff loadWidth storeWidth n srcKept (by decide) apart⟩

theorem Entry.radix_replay {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (past : Replay (images s.pc) s pre u) (pc : u.pc = s.pc + 0x54e#64)
    (sp : u.reg 2 = s.reg 2 - 944#64) (source : u.reg 25 = s.pc + 0x1820#64) :
    Replay (images s.pc) u (observations copyRadixSquare u) (run copyRadixSquare u) ∧
      CopyResult u (run copyRadixSquare u) 25 2 0x48 0x320 4 := by
  obtain ⟨data, copied⟩ := h.image_copy_resources past 25 0x1820 0x48 0x320 4 4 4 sp source
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← radix_copy_definition] at data copied
  have checked : checkFragment (images s.pc) .verify 0x54e copyRadixSquare = true := preparation_sites.2.1
  exact ⟨wrapper_replay checked pc (past.keeps_code h.loaded) (past.keeps_exec (h.executable .verify)) data, copied⟩

private theorem Entry.address_copy_replay {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (past : Replay (images s.pc) s pre u)
    (codeOff imageOff disp fromOff toOff n : Nat)
    (displacement : codeOff + 0x1000 + disp = imageOff)
    (sourceAlign : (imageOff + fromOff) % 8 = 0) (destAlign : toOff % 8 = 0)
    (sourceFit : imageOff + fromOff + 8 * n ≤ 0x1988) (targetFit : toOff + 8 * n ≤ 944)
    (pc : u.pc = s.pc + BitVec.ofNat 64 codeOff) (sp : u.reg 2 = s.reg 2 - 944#64)
    (headChecked : checkFragment (images s.pc) .verify codeOff (globalAddress (BitVec.ofNat 64 disp)) = true)
    (tailChecked : checkFragment (images s.pc) .verify (codeOff + 8) (copyPrefix 6 2 fromOff toOff 4 2 n) = true) :
    let head := globalAddress (BitVec.ofNat 64 disp)
    let t := run head u
    let tail := copyPrefix 6 2 fromOff toOff 4 2 n
    Replay (images s.pc) u (observations head u ++ observations tail t) (run (head ++ tail) u) ∧
      CopyResult t (run (head ++ tail) u) 6 2 fromOff toOff n := by
  dsimp only
  let head := globalAddress (BitVec.ofNat 64 disp)
  let t := run head u
  let tail := copyPrefix 6 2 fromOff toOff 4 2 n
  have headData : DataGrants head u := ⟨rfl, rfl, trivial⟩
  have front := wrapper_replay headChecked pc (past.keeps_code h.loaded)
    (past.keeps_exec (h.executable .verify)) headData
  have effect : GlobalAddress u t (BitVec.ofNat 64 disp) := global_address_effect u _
  have tsp : t.reg 2 = s.reg 2 - 944#64 := (effect.saved 2 (by decide)).trans sp
  have src : t.reg 6 = s.pc + BitVec.ofNat 64 imageOff := by
    rw [effect.address, pc]
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using
      congrArg (fun off => s.pc + BitVec.ofNat 64 off) displacement
  have tpc : t.pc = s.pc + BitVec.ofNat 64 (codeOff + 8) := by
    rw [effect.pc, pc, BitVec.ofNat_add, BitVec.add_assoc]
  obtain ⟨data, copied⟩ := h.image_copy_resources (past.append front) 6 imageOff fromOff toOff 4 2 n
    tsp src (by decide) sourceAlign destAlign sourceFit targetFit
  have back := wrapper_replay tailChecked tpc ((past.append front).keeps_code h.loaded)
    ((past.append front).keeps_exec (h.executable .verify)) data
  have same : run (head ++ tail) u = run tail t := by simp only [run, List.foldl_append, t]
  exact ⟨same.symm ▸ front.append back, same.symm ▸ copied⟩

theorem Entry.coordinates_replay {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (past : Replay (images s.pc) s pre u) (pc : u.pc = s.pc + 0x56e#64) (sp : u.reg 2 = s.reg 2 - 944#64) :
    Replay (images s.pc) u (observations (globalAddress 0x31a) u ++
      observations (copyPrefix 6 2 0 0x60 4 2 8) (run (globalAddress 0x31a) u)) (run copyGeneratorCoordinates u) ∧
      CopyResult (run (globalAddress 0x31a) u) (run copyGeneratorCoordinates u) 6 2 0 0x60 8 := by
  rw [coordinates_copy_definition]
  have head : checkFragment (images 0) .verify 0x56e (globalAddress 0x31a) = true := by decide +kernel
  have tail : checkFragment (images 0) .verify 0x576 (copyPrefix 6 2 0 0x60 4 2 8) = true := by decide +kernel
  exact h.address_copy_replay past 0x56e 0x1888 0x31a 0 0x60 8
    (by decide) (by decide) (by decide) (by decide) (by decide) pc sp head tail

theorem Entry.height_replay {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (past : Replay (images s.pc) s pre u) (pc : u.pc = s.pc + 0x5a6#64) (sp : u.reg 2 = s.reg 2 - 944#64) :
    Replay (images s.pc) u (observations (globalAddress 0x212) u ++
      observations (copyPrefix 6 2 0x28 0xa0 4 2 4) (run (globalAddress 0x212) u)) (run copyGeneratorHeight u) ∧
      CopyResult (run (globalAddress 0x212) u) (run copyGeneratorHeight u) 6 2 0x28 0xa0 4 := by
  rw [height_copy_definition]
  have head : checkFragment (images 0) .verify 0x5a6 (globalAddress 0x212) = true := by decide +kernel
  have tail : checkFragment (images 0) .verify 0x5ae (copyPrefix 6 2 0x28 0xa0 4 2 4) = true := by decide +kernel
  exact h.address_copy_replay past 0x5a6 0x17b8 0x212 0x28 0xa0 4
    (by decide) (by decide) (by decide) (by decide) (by decide) pc sp head tail

set_option linter.unusedSimpArgs false in
private theorem init_data_events (s : CPU) : dataEvents initializeScalarOne s =
    [0x300, 0x308, 0x310, 0x318].map fun off => Access.write (s.reg 2 + off) .double := by
  simp (config := {decide := true}) [initializeScalarOne, dataEvents, scalar, Op.step, Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]

theorem Entry.initialize_replay {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (past : Replay (images s.pc) s pre u) (pc : u.pc = s.pc + 0x53c#64) (sp : u.reg 2 = s.reg 2 - 944#64) :
    Replay (images s.pc) u (observations initializeScalarOne u) (run initializeScalarOne u) := by
  have checked : checkFragment (images s.pc) .verify 0x53c initializeScalarOne = true := preparation_sites.1
  apply wrapper_replay checked pc (past.keeps_code h.loaded) (past.keeps_exec (h.executable .verify))
  apply data_grants
  rw [init_data_events]
  intro access found
  obtain ⟨off, picked, rfl⟩ := List.mem_map.mp found
  simp only [List.mem_cons, List.not_mem_nil, or_false] at picked
  have base : u.reg 2 = (stack s).base + 992#64 := by
    rw [sp]
    change s.reg 2 - 944#64 = s.reg 2 - 1936#64 + 992#64
    bv_omega
  let writes := Writable.replay h.stackWrite past
  rw [base, BitVec.add_assoc]
  rcases picked with rfl | rfl | rfl | rfl
  · exact writes.window 1760 (by decide) (by change _ ≤ 1936; decide)
  · exact writes.window 1768 (by decide) (by change _ ≤ 1936; decide)
  · exact writes.window 1776 (by decide) (by change _ ≤ 1936; decide)
  · exact writes.window 1784 (by decide) (by change _ ≤ 1936; decide)

end Discv5.Imported.Secp256k1Verify.RISCV64
