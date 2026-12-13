import ImportedProofs.Secp256k1PointAffine.RISCV64.UserCertificates
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Add00
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Add01
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Add02
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Add03
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Lift00
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Lift01
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Lift02
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Lift03
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Lift04
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Lift05
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Lift06
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Lift07
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Lift08
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Lift09
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Lift10
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Lift11
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Subtract00
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Subtract01
import ImportedProofs.Secp256k1LiftX.RISCV64.UserDecode.Subtract02

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Loaded)
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (Op valid callerInstruction)
open Crypto.ARM64.Imported (address_reconstruct)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open LeanRV64D

set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

structure UserCertificates (family : Images Routine) : Prop where
  packed : ∀ r chunk, chunk ∈ family.bytes r → ChunkPacked chunk
  valid : ∀ r chunk op, chunk ∈ family.bytes r → family.decoder r chunk = some op → valid op = true
  decoder : ∀ r m, UserDecodeProfile m → ∀ i < (family.bytes r).length,
    ChunkImageDecodeAt callerInstruction (family.decoder r) (family.bytes r) m i

private theorem lift_certificates (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (bound : i < ((images 0).bytes .lift).length) :
    ChunkImageDecodeAt callerInstruction ((images 0).decoder .lift)
      ((images 0).bytes .lift) m i := by
  have total : ((images 0).bytes .lift).length = 238 := by decide +kernel
  rw [total] at bound
  by_cases i < 20 <;> try
    exact Lift00Decode m profile i (by
      simp only [Lift00Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 40 <;> try
    exact Lift01Decode m profile i (by
      simp only [Lift01Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 60 <;> try
    exact Lift02Decode m profile i (by
      simp only [Lift02Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 80 <;> try
    exact Lift03Decode m profile i (by
      simp only [Lift03Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 100 <;> try
    exact Lift04Decode m profile i (by
      simp only [Lift04Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 120 <;> try
    exact Lift05Decode m profile i (by
      simp only [Lift05Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 140 <;> try
    exact Lift06Decode m profile i (by
      simp only [Lift06Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 160 <;> try
    exact Lift07Decode m profile i (by
      simp only [Lift07Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 180 <;> try
    exact Lift08Decode m profile i (by
      simp only [Lift08Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 200 <;> try
    exact Lift09Decode m profile i (by
      simp only [Lift09Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 220 <;> try
    exact Lift10Decode m profile i (by
      simp only [Lift10Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  exact Lift11Decode m profile i (by
    simp only [Lift11Indexes, List.mem_cons, List.not_mem_nil]
    omega)

private theorem add_certificates (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (bound : i < ((images 0).bytes .add).length) :
    ChunkImageDecodeAt callerInstruction ((images 0).decoder .add)
      ((images 0).bytes .add) m i := by
  have total : ((images 0).bytes .add).length = 65 := by decide +kernel
  rw [total] at bound
  by_cases i < 20 <;> try
    exact Add00Decode m profile i (by
      simp only [Add00Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 40 <;> try
    exact Add01Decode m profile i (by
      simp only [Add01Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 60 <;> try
    exact Add02Decode m profile i (by
      simp only [Add02Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  exact Add03Decode m profile i (by
    simp only [Add03Indexes, List.mem_cons, List.not_mem_nil]
    omega)

private theorem subtract_certificates (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (bound : i < ((images 0).bytes .subtract).length) :
    ChunkImageDecodeAt callerInstruction ((images 0).decoder .subtract)
      ((images 0).bytes .subtract) m i := by
  have total : ((images 0).bytes .subtract).length = 53 := by decide +kernel
  rw [total] at bound
  by_cases i < 20 <;> try
    exact Subtract00Decode m profile i (by
      simp only [Subtract00Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 40 <;> try
    exact Subtract01Decode m profile i (by
      simp only [Subtract01Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  exact Subtract02Decode m profile i (by
    simp only [Subtract02Indexes, List.mem_cons, List.not_mem_nil]
    omega)


private theorem packed_images (r : Routine) :
    ((images 0).bytes r).all (fun chunk =>
      @decide (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)) = true := by
  cases r <;> decide +kernel

private theorem valid_images (r : Routine) :
    ((images 0).bytes r).all (fun chunk => (((images 0).decoder r chunk).any valid)) = true := by
  cases r <;> decide +kernel

theorem user_certificates (base : Addr) : UserCertificates (images base) where
  packed r chunk member :=
    @of_decide_eq_true (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)
      (List.all_eq_true.mp (packed_images r) chunk member)
  valid r chunk op member decoded := by
    have checked := List.all_eq_true.mp (valid_images r) chunk member
    change (images 0).decoder r chunk = some op at decoded
    simpa only [decoded, Option.any_some] using checked
  decoder r m profile i := by
    have child := Discv5.Imported.Secp256k1PointAffine.RISCV64.affine_user_certificates 0
    cases r
    · exact lift_certificates m profile i
    · exact child.decoder .exponentiate m profile i
    · exact child.decoder .multiply m profile i
    · exact add_certificates m profile i
    · exact subtract_certificates m profile i

set_option maxRecDepth 60000 in
theorem user_lift_step {base : Addr} {r : Routine} {s : CPU} {op : Op}
    {layout : TranslatedMemory} {m : RegisterMachine}
    (loaded : Loaded (images base) s.mem)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetch : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (fetched : (images base).fetch r s = some op)
    (even : s.pc.toNat % 2 = 0) (executable : s.mem.canExec s.pc 4 = true)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ callerInstruction (op.width, ast) = some op ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧
      NativeEffects m out := by
  let family := images base
  let off := (s.pc - family.address r).toNat
  have atPC : s.pc = family.address r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
  have d : ∃ localOp, family.decode r off = some localOp := by
    unfold Images.fetch at fetched
    obtain ⟨found, h, _⟩ := Option.bind_eq_some_iff.mp fetched
    exact ⟨found, h⟩
  obtain ⟨localOp, h⟩ := d
  have same : localOp = op := Option.some.inj ((family.fetch_loaded loaded atPC
    (s.pc - family.address r).isLt h).symm.trans fetched)
  subst localOp
  obtain ⟨site⟩ := family.decoded_bytes h
  have member : site.bytes ∈ family.bytes r := (congrArg (site.bytes ∈ ·) site.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have code := loaded.bytes r
  have cert := user_certificates base
  have certificate := cert.decoder r m profile _ (DecodedBytes.live_chunk site code).1
  obtain ⟨ast, decoded, projected⟩ := certified_packed_chunk_fetched site code atPC
    (cert.packed r _ member) certificate
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetchRun := fetchVirtual layout m s view compressed fetch (halfwordAddress s.pc even) executable
  obtain ⟨out, step, next, system, frame, effects⟩ :=
    Discv5.Imported.Secp256k1PointAffine.RISCV64.affine_projected_user
      view even (cert.valid r _ _ member site.decoded) nextProfile data
      (List.all_eq_true.mp allowed) projected
  exact ⟨ast, out, stepScalar_of_fetch fetchRun decoded compressed step, projected, next, system, frame, effects⟩

end Discv5.Imported.Secp256k1LiftX.RISCV64
