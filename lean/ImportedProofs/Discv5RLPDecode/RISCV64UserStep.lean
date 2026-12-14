import ImportedProofs.Discv5RLPDecode.RISCV64UserDecode
import ImportedProofs.Discv5RLPDecode.RISCV64Expected
import ImportedProofs.Discv5ReseedRISCV64.UserStep
import RlpProofs.RISCV64.ControlCode

namespace Discv5.RLPDecode.RISCV64User

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Rlp.RISCV64

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

private theorem scalar_addi_valid {inst : instruction} {dst src : Crypto.RISCV64.Reg} {imm : Addr}
    (decoded : scalar inst = some (.addi dst src imm)) : validOperands (.addi dst src imm) = true := by
  unfold scalar at decoded
  split at decoded <;> try cases decoded
  · simp [validOperands]
    bv_kernel
  · rename_i branch
    cases branch <;> cases decoded

private theorem scalarOp_addi_valid {inst : instruction} {dst src : Crypto.RISCV64.Reg} {imm : Addr}
    (decoded : scalarOp inst = some (.addi dst src imm)) : validOperands (.addi dst src imm) = true := by
  unfold scalarOp at decoded
  split at decoded
  · cases decoded
    decide
  · split at decoded <;> exact scalar_addi_valid decoded

private theorem retireSub {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) (d l r : Crypto.RISCV64.Reg) :
    VirtualRetires layout m 4 (.RTYPE (.Regidx r, .Regidx l, .Regidx d, .SUB))
      ((Crypto.HMACSHA256.RISCV64.Op.sub d l r).step s) := by
  obtain ⟨out, retired, regs, memory, system, effects⟩ :=
    retireGprEffects m s view.regs 4 (.RTYPE (.Regidx r, .Regidx l, .Regidx d, .SUB))
      d _ (run_RTYPE _ s (view.regs.next _) d l r .SUB)
  refine ⟨out, retired, ⟨regs, ?_⟩, system, RAMFrame.same memory, effects⟩
  intro p observed
  rw [memory]
  exact view.ram p observed

private theorem actualProjection {m : RegisterMachine} {s : CPU}
    {layout : TranslatedMemory} {ast : instruction} {op : Op}
    (view : VirtualState layout m s) (even : s.pc.toNat % 2 = 0)
    (valid : op.valid = true)
    (profile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    (decoded : userProjection (op.width, ast) = some op) :
    VirtualRetires layout m op.width ast (op.step s) := by
  generalize w : op.width = width at profile data decoded ⊢
  unfold userProjection at decoded
  split at decoded
  · rename_i r l d
    obtain rfl := Option.some.inj decoded
    cases r; cases l; cases d; subst width
    exact retireSub view _ _ _
  · cases form : scalarOp ast with
    | none => simp [form] at decoded
    | some o =>
      simp only [form, Option.map_some, Option.some.injEq] at decoded
      subst op
      have admissible : validOperands o = true := by
        cases o with
        | addi => exact scalarOp_addi_valid form
        | _ => exact valid
      exact projectedVirtual view form admissible even profile data
        (fun a h => List.all_eq_true.mp allowed a (List.mem_cons_of_mem _ h))

theorem step_user {off : Nat} {entryBase : Addr}
    {s : CPU} {op : Op} {m : RegisterMachine} {layout : TranslatedMemory}
    (pc : s.pc = Routine.decode.address entryBase + BitVec.ofNat 64 off)
    (site : Routine.decode.opAt off = some op)
    (even : s.pc.toNat % 2 = 0) (image : LinkedImage entryBase s)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true)
    (view : VirtualState layout m s) (profile : UserDecodeProfile m)
    (nextProfile : UserDecodeProfile (setNextPC m (s.advance op.width).pc))
    (fetchAuthority : FetchAuthority layout m s)
    (data : VirtualData layout (setNextPC m (s.advance op.width).pc) s) :
    ∃ ast out, userProjection (op.width, ast) = some op ∧
      stepScalar.run m = .ok (some ast) out ∧
      VirtualState layout out (op.step s) ∧ SystemRegistersAgree m out ∧
      RAMFrame layout.owned m out ∧ NativeEffects m out := by
  obtain ⟨loc⟩ := Routine.site site
  have live := DecodedBytes.live_chunk loc (image.loaded .decode)
  have member : loc.bytes ∈ Routine.decode.instructions :=
    (congrArg (loc.bytes ∈ ·) loc.partition).mpr (List.mem_append_right _ List.mem_cons_self)
  have packed := Routine.decode.packed _ member
  obtain ⟨ast, decode, projection⟩ :=
    certified_packed_chunk_fetched loc (image.loaded .decode) pc packed
      (userCertificate m profile loc.before.length live.1)
  have fit : off + 4 ≤ byteLength Routine.decode.instructions + 2 := by
    have low : 2 ≤ loc.bytes.size := by unfold ChunkPacked at packed; split at packed <;> omega
    have pos : off = byteLength loc.before := by simpa using loc.address
    have total : byteLength Routine.decode.instructions = off + loc.bytes.size + byteLength loc.after := by
      simpa [byteLength, pos, Nat.add_assoc] using congrArg byteLength loc.partition
    omega
  have executable : s.mem.canExec s.pc 4 = true := by
    apply (allPerm_true_iff _ (·.x) _ _).mpr
    intro j hit
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ (·.x) _ _).mp (image.executable .decode) _ (by omega)
  have valid := Routine.decode.valid _ member
  rw [loc.decoded] at valid
  change op.valid = true at valid
  have compressed := run_currentlyEnabled_zca m profile.misa
  have fetch := fetchVirtual layout m s view compressed fetchAuthority (halfwordAddress _ even) executable
  obtain ⟨out, retired, state, sys, frame, effects⟩ :=
    actualProjection view even valid nextProfile data allowed projection
  exact ⟨ast, out, projection, stepScalar_of_fetch fetch decode compressed retired, state, sys, frame, effects⟩

private theorem batchPreserves {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m : RegisterMachine} {s : CPU} (view : VirtualState layout m s)
    (batch : List (PeerWrite layout ordinary)) :
    SystemRegistersAgree m (applyBatch m batch) ∧ RAMFrame ordinary m (applyBatch m batch) ∧
      VirtualState layout (applyBatch m batch) s ∧ NativeEffects m (applyBatch m batch) := by
  induction batch generalizing m with
  | nil => exact ⟨fun _ _ => rfl, RAMFrame.refl _ _, view, NativeEffects.refl _⟩
  | cons patch tail ih =>
    obtain ⟨system, frame, agree, effects⟩ := ih (applyPeer_view view (some patch))
    have head : NativeEffects m (applyPeer m (some patch)) := ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨(applyPeer_sys m (some patch)).trans system,
      (applyPeer_frame m (some patch)).trans frame, agree, head.trans effects⟩

/-- Retire the proved decoder path inside the actual User translation.
The schedule is arbitrary and each retirement produces its original Sail AST. -/
theorem replay_user_path {p : Rlp.Baseline.Placement} {initial s result : CPU}
    {rows : List (CPU × Op)} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine}
    (path : ControlPath .decode p.code.base s rows result)
    (image : LinkedImage p.code.base s)
    (align : ∀ row ∈ rows, row.1.pc.toNat % 2 = 0)
    (permits : ∀ row ∈ rows, (row.2.accesses row.1).all (Access.permitted row.1.mem) = true)
    (platform : PeerPlatform layout ordinary entered initial)
    (permissions : SamePermission initial s)
    (stable : SystemRegistersAgree entered m)
    (physical : RAMFrame ordinary entered m)
    (view : VirtualState layout m s)
    (peers : List (List (PeerWrite layout ordinary))) (ticks : peers.length = rows.length) :
    ∃ final asts, BatchLocalPath layout ordinary m s peers asts (rows.map (fun r => observation r.2 r.1)) final result ∧
      asts.length = rows.length ∧ VirtualState layout final result ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ NativeEffects m final ∧
      ((∀ peer ∈ peers, peer = []) → RAMFrame layout.owned m final) := by
  induction path generalizing m peers with
  | nil =>
    cases peers with
    | nil => exact ⟨m, [], .nil _ _, rfl, view, fun _ _ => rfl, RAMFrame.refl _ _, NativeEffects.refl _,
      fun _ => RAMFrame.refl _ _⟩
    | cons => simp at ticks
  | @cons before finish rows off op pc site tail ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer peers =>
      let current := applyBatch m peer
      obtain ⟨peerStable, peerPhysical, currentView, peerEffects⟩ := batchPreserves view peer
      have currentStable := stable.trans peerStable
      have ⟨fetch, data⟩ := platform.ram current before currentStable permissions
        (physical.trans peerPhysical) currentView
      have profile := platform.native current currentStable
      have nextProfile := platform.native _ (currentStable.trans (SystemRegistersAgree.setNextPC current (before.advance op.width).pc))
      have seen : (before, op) ∈ (before, op) :: rows := List.mem_cons_self
      have allowed := permits _ seen
      obtain ⟨ast, middle, projection, retire, nextView, restStable, restPhysical, effects⟩ :=
        step_user pc site (align _ seen) image allowed currentView profile nextProfile fetch (data _)
      have writes := frame_widen restPhysical platform.ownsOrdinary
      have permissions' : SamePermission initial (op.step before) :=
        fun addr => (permissions addr).trans (op.permissions before addr).symm
      obtain ⟨final, asts, rest, count, agreed, endStable, endPhysical, endEffects, idleFrame⟩ :=
        ih (image.keep op allowed) (fun row hit => align row (List.mem_cons_of_mem _ hit))
          (fun row hit => permits row (List.mem_cons_of_mem _ hit)) permissions'
          (currentStable.trans restStable) ((physical.trans peerPhysical).trans writes)
          nextView peers (by simpa using ticks)
      refine ⟨final, ast :: asts, .cons currentView projection retire restPhysical rest, by simp [count], agreed,
        (peerStable.trans restStable).trans endStable, (peerPhysical.trans writes).trans endPhysical,
        peerEffects.trans (effects.trans endEffects), ?_⟩
      intro idle
      have noChange : current = m := by
        change applyBatch m peer = m
        rw [idle peer List.mem_cons_self]
        rfl
      have joined : RAMFrame layout.owned current final :=
        restPhysical.trans (idleFrame fun tick member => idle tick (List.mem_cons_of_mem _ member))
      rw [noChange] at joined
      exact joined

end Discv5.RLPDecode.RISCV64User
