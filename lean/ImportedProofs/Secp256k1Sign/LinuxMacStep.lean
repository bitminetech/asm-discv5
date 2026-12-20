import ImportedProofs.Discv5ReseedRISCV64.UserSHAPath
import ImportedProofs.Secp256k1Sign.LinuxMacEntry
import ImportedProofs.Secp256k1Sign.LinuxMacKey
import ImportedProofs.Secp256k1Sign.LinuxMacFinish
import ImportedProofs.Discv5SendWhoareyouRISCV64.UserNestedPure
import Proofs.HMACSHA256.RISCV64EntrySailPlacement

namespace Discv5.IDSign.RISCV64.Linux
open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine)
open Discv5.Reseed.RISCV64 Discv5.SendWhoareyou.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)

set_option maxHeartbeats 30000000
set_option maxRecDepth 150000

private theorem scalar_addi_valid {inst : instruction} {dst src : Reg} {imm : Addr}
    (decoded : scalar inst = some (.addi dst src imm)) : validOperands (.addi dst src imm) = true := by
  unfold scalar at decoded
  split at decoded <;> try cases decoded
  · simp [validOperands]
    bv_kernel
  · rename_i branch
    cases branch <;> cases decoded

private theorem scalarOp_addi_valid {inst : instruction} {dst src : Reg} {imm : Addr}
    (decoded : scalarOp inst = some (.addi dst src imm)) : validOperands (.addi dst src imm) = true := by
  unfold scalarOp at decoded
  split at decoded
  · cases decoded
    decide
  · split at decoded <;> exact scalar_addi_valid decoded

private theorem mac_projected {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) {ast : instruction} {op : Crypto.HMACSHA256.RISCV64.Op}
    (even : s.pc.toNat % 2 = 0) (valid : validHmac op = true)
    (profile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
    (projection : hmacInstruction (op.width, ast) = some op) :
    VirtualRetires layout m op.width ast (op.step s) := by
  generalize width : op.width = bytes at profile data projection ⊢
  unfold hmacInstruction at projection
  simp only at projection
  split at projection
  next y x d =>
    obtain rfl := Option.some.inj projection
    cases y; cases x; cases d; subst bytes
    exact userSub view _ _ _
  next imm d =>
    obtain rfl := Option.some.inj projection
    cases d; subst bytes
    exact userLui view _ _
  next imm d =>
    obtain rfl := Option.some.inj projection
    cases d; subst bytes
    exact userJal view profile _ _ (evenAddress_add even (beq_iff_eq.mp valid))
  next d r =>
    obtain rfl := Option.some.inj projection
    subst bytes
    exact userCompressedSub view d r
  next operands =>
    obtain ⟨imm, d⟩ := operands
    cases d
    change some (.scalar ⟨.addi _ 0 (((imm.signExtend 20) ++ 0#12).signExtend 64), bytes⟩) =
      some op at projection
    obtain rfl := Option.some.inj projection
    exact userCompressedLui view _ imm bytes
  next =>
    cases form : scalarOp ast with
    | none => simp [shaInstruction, form] at projection
    | some o =>
      have same : Crypto.HMACSHA256.RISCV64.Op.scalar ⟨o, bytes⟩ = op := by
        simpa [shaInstruction, form] using projection
      subst op
      have admissible : validOperands o = true := by
        cases o with
        | addi => exact scalarOp_addi_valid form
        | _ => exact valid
      exact projectedVirtual view form admissible even profile data
        (fun a h => permissions a (List.mem_cons_of_mem _ h))

open Crypto.HMACSHA256.RISCV64
local notation "MacOp" => Crypto.HMACSHA256.RISCV64.Op

private theorem local_hmac_only {base : Addr} {s : CPU} {r : Routine} {op : MacOp}
    (member : r ∈ localBodies)
    (fetched : r.fetch (Crypto.HMACSHA256.RISCV64.decodeAt r) Crypto.HMACSHA256.RISCV64.Op.width (routineAddress base r) s.pc s.mem.read8 = some op)
    (hit : linkedCode base s.pc) : HMACBody r := by
  let off := (s.pc - routineAddress base r).toNat
  have fits : off < r.image.size := by
    by_contra absent
    simp only [Routine.fetch, guard, show ¬(s.pc - routineAddress base r).toNat < r.image.size from absent,
      if_false, failure, Bind.bind, Option.bind, reduceCtorEq] at fetched
  have address := address_reconstruct (routineAddress base r) s.pc
  have intervals := linked_intervals hit
  simp only [localBodies, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact .entry
  · exact .key
  · exact .finish
  · have atPC : (s.pc - base).toNat = 304 + off := by
      rw [← address]
      exact routine_relative 304 off Crypto.HKDFSHA256.RISCV64.extract.image.size base fits (by decide +kernel)
    have bound : Crypto.HKDFSHA256.RISCV64.extract.image.size ≤ 512 := by decide +kernel
    omega
  · have atPC : (s.pc - base).toNat = 320 + off := by
      rw [← address]
      exact routine_relative 320 off Crypto.HKDFSHA256.RISCV64.expand.image.size base fits (by decide +kernel)
    have bound : Crypto.HKDFSHA256.RISCV64.expand.image.size ≤ 496 := by decide +kernel
    omega


private def good (r : Routine) (off : Nat) :=
  match Crypto.HMACSHA256.RISCV64.decodeAt r off with
  | none => false
  | some op => decide (decodeAtBound r off r.image.size = some op ∧
      op.width = packedWidth r off ∧ validHmac op = true)

private theorem good_image {r : Routine} (body : HMACBody r) :
    (acceptedOffsets r).all (good r) = true := by
  cases body <;> decide +kernel

theorem mac_decode {r : Routine} (body : HMACBody r) {off : Nat} {op : MacOp}
    (inside : off < r.image.size)
    (legacy : Crypto.HMACSHA256.RISCV64.decodeAt r off = some op)
    (m : RegisterMachine) (profile : UserDecodeProfile m) :
    ∃ ast, 2 ≤ op.width ∧
      decodeResult m (fun idx => r.image[idx]!.toBitVec) off r.image.size =
        some (op.width, .ok ast m) ∧ hmacInstruction (op.width, ast) = some op ∧
      validHmac op = true := by
  have hit := accepted_mem inside legacy
  have fields := List.all_eq_true.mp (good_image body) off hit
  simp only [good,legacy,decide_eq_true_eq] at fields
  have cert : HMACImageDecodeAt r m off := by
    cases body with
    | entry => exact entry_decoded m profile off hit
    | key => exact key_decoded m profile off hit
    | finish => exact finish_decoded m profile off hit
  obtain ⟨bytes,ast,old,decoded,projected,bridge⟩ := cert
  rw [fields.1] at bridge
  cases Option.some.inj bridge
  have len := runtime_width decoded
  rw [fields.2.1.trans len.symm]
  refine ⟨ast,?_,decoded,projected,fields.2.2⟩
  rw [len]
  simp only [packedWidth]
  split <;> decide

theorem mac_step {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU} {base : Addr}
    {r : Routine} {op : MacOp} (member : r ∈ localBodies)
    (fetched : r.fetch (Crypto.HMACSHA256.RISCV64.decodeAt r) Crypto.HMACSHA256.RISCV64.Op.width
      (routineAddress base r) s.pc s.mem.read8 = some op)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    (hit : linkedCode base s.pc)
    (exec : ∀ a, HMACBody a → s.mem.canExec (routineAddress base a) (a.image.size + 2) = true)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetch : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s) :
    ∃ ast out, stepScalar.run m = .ok (some ast) out ∧ hmacInstruction (op.width, ast) = some op ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧ RAMFrame layout.owned m out ∧
      NativeEffects m out ∧ s.mem.canExec s.pc 4 = true := by
  have body := local_hmac_only member fetched hit
  let off := (s.pc - routineAddress base r).toNat
  obtain ⟨legacy,within,_⟩ := linked_fetch_bytes r base s op fetched
  have positive := fetched_positive fetched
  change off + op.width ≤ r.image.size at within
  obtain ⟨ast,minimum,cert,projection,legal⟩ :=
    mac_decode body (off := off) (by omega) legacy m profile
  have bits := hmac_decode_from_linked_memory r base m s op ast _ fetched rfl minimum cert
  have perm := List.all_eq_true.mp allowed (.fetch s.pc op.width) List.mem_cons_self
  have even : s.pc.toNat % 2 = 0 := by
    simp only [Access.permitted,Bool.and_eq_true,beq_iff_eq] at perm
    exact perm.1
  have executable : s.mem.canExec s.pc 4 = true := by
    have addr : s.pc = routineAddress base r + BitVec.ofNat 64 off := (address_reconstruct _ _).symm
    rw [addr]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j size
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp (exec r body) (off+j) (by omega)
  have compressed := run_currentlyEnabled_zca m profile.misa
  have read := fetchVirtual layout m s view compressed fetch (halfwordAddress s.pc even) executable
  obtain ⟨out,retired,state,system,frame,effects⟩ :=
    mac_projected view even legal nextProfile data (List.all_eq_true.mp allowed) projection
  exact ⟨ast,out,stepScalar_of_fetch read bits compressed retired,projection,state,system,frame,effects,executable⟩

end Discv5.IDSign.RISCV64.Linux
