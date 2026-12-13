import ImportedProofs.Secp256k1Verify.X86_64.PointDecision
import ImportedProofs.Secp256k1Verify.X86_64.HashStage
import ImportedProofs.Secp256k1Verify.X86_64.PointChain
import Proofs.P256PointLoad.WordMemory

namespace Discv5.Imported.Secp256k1Verify.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (dataEvents data_grants_of_events localAccesses DataGrants loadWord load_word_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Crypto.P256.PointLoad (words_value_injective)
open Crypto.P256.ModPow.X86_64 (checked_access)
open Crypto.P256.ModMul.X86_64 (readLimbs)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

private def stackReads (s : Cpu) (off : Nat) : List DataAccess :=
  [0,8,16,24].map fun j => ⟨false,s.regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 j,8⟩

set_option linter.unusedSimpArgs false in
private theorem load_access (s : Cpu) (live : s.ms = none) :
    dataEvents loadAffineX s = some (stackReads s 480) := by
  have access (u : Cpu) (r : GPR) (off : Val) :
      localAccesses u (loadWord r .rsp off 8) = some [⟨false,u.regs.get .rsp+off,8⟩] := by
    simp [loadWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]
  simp (config := {decide := true}) [loadAffineX, stackReads, dataEvents, access,
    load_word_effect, live, Regs.get_set_ne, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
private theorem compare_access (s : Cpu) (live : s.ms = none) :
    dataEvents comparePoint s = some (stackReads s 544) := by
  have access (u : Cpu) (r : GPR) (off : Val) :
      localAccesses u (xorSlot r off) = some [⟨false,u.regs.get .rsp+off,8⟩] := by
    simp [xorSlot, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]
  have noAccess (u : Cpu) (r t : GPR) : localAccesses u (join r t) = some [] := rfl
  simp (config := {decide := true}) [comparePoint, stackReads, dataEvents, access, noAccess,
    xor_slot, join_effect, live, Regs.get_set_ne, BitVec.add_assoc]

private theorem Entry.stack_grants {s u : Cpu} {a : Authority} (h : Entry s a)
    (off : Nat) (fit : off+32 ≤ 888) (sp : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (ops : List Instr) (access : dataEvents ops u = some (stackReads u off)) : DataGrants a ops u := by
  apply data_grants_of_events access
  intro event member p byte
  simp only [stackReads, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at member
  obtain ⟨d,picked,rfl⟩ := member
  have limit : d ≤ 24 := by rcases picked with rfl | rfl | rfl | rfl <;> decide
  have atSlot : u.regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 d =
      (stack s).base + BitVec.ofNat 64 (920+off+d) := by
    rw [sp, BitVec.ofNat_add, BitVec.ofNat_add]
    change s.regs.get .rsp - 888#64 + _ + _ = (s.regs.get .rsp - 1808#64) + (920#64 + _ + _)
    bv_omega
  rw [atSlot] at byte
  exact checked_access false h.stackRead.extent h.stackRead.read (920+off+d) 8
    (by change _ ≤ 1808; omega) p byte

noncomputable section
local instance (a b : Crypto.P256.ModAdd.Words) : Decidable (a = b) := Classical.propDecidable _

structure Decision (s u t : Cpu) (expected : Bool) : Prop where
  pc : t.rip = s.rip + 0x453#64
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp - 888#64
  output : t.regs.get .rbx = s.regs.get .rcx
  verdict : t.regs.get .rbp = if expected then 1#64 else 0#64
  memory : t.mem = u.mem

private theorem load_keeps_order (u : Cpu) (live : u.ms = none) :
    (execute loadAffineX u).regs.get .r15 = u.regs.get .r15 := by
  simp (config := {decide := true}) [loadAffineX, execute, load_word_effect, live, Regs.get_set_ne]

private theorem load_count : loadAffineX.length = 4 := by decide +kernel
private theorem compare_count : comparePoint.length = 7 := by decide +kernel

attribute [local irreducible] loadAffineX comparePoint reduceOrder

def DecisionTrace (s u : Cpu) (events : List Event) : Prop :=
  ∃ v w x, LocalTraceAt s u 0x3db ∧ LocalTraceAt s v 0x3fb ∧ LocalTraceAt s w 0x426 ∧
    LocalTraceAt s x 0x44f ∧ v.regs.get .r15 = s.rip + 0x1830#64 ∧
    events = ((parentTrace loadAffineX u ++ reducedTrace v) ++ parentTrace comparePoint w) ++ flagEvents [setResult] x

theorem Entry.decide_point_observed {s u : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (curve : CurveConstants s) (past : LinkedReplay (fullFamily s.rip) a s pre u)
    (pc : u.rip = s.rip + 0x3db#64) (state : ScalarState s u)
    {r : Nat} {expected : Bool} (rAt : localWord s u 544 = r)
    (correct : decide (localWord s u 480 % order = r) = expected) :
    ∃ t events, LinkedReplay (fullFamily s.rip) a u events t ∧ Decision s u t expected ∧ events.length ≤ 24 ∧ DecisionTrace s u events := by
  let v := execute loadAffineX u
  let w := execute reduceOrder v
  let x := execute comparePoint w
  let t := step setResult x
  let root := h.executable .verify
  have loaded := affine_x_effect u state.live
  have vPC : v.rip = s.rip + 0x3fb#64 := by rw [loaded.2.2.2.2.2.1, pc, BitVec.add_assoc]; rfl
  have vSP := loaded.2.2.1.trans state.stack
  have vLive := loaded.2.2.2.2.2.2
  have vOrder : v.regs.get .r15 = s.rip + 0x1830#64 :=
    (load_keeps_order u state.live).trans state.orderPtr
  have load := path_replay decision_sites.1 pc (past.keeps_code root (h.code .verify))
    ⟨root.code,root.separate⟩ (h.stack_grants 480 (by decide) state.stack _ (load_access u state.live)) vLive
  have seen := past.append (widen_replay load)
  have reduce := h.reduce_stage 0x3fb vPC vLive vOrder (seen.keeps_code root (h.code .verify))
    reduction_sites.2.2.1 reduction_sites.2.2.2
  have reduced := reduce_order_effect v vLive (h.order_at curve vOrder (by rw [loaded.2.1]; exact state.stable))
  have wPC : w.rip = s.rip + 0x426#64 := by rw [reduced.pc, vPC, BitVec.add_assoc]; rfl
  have unchanged (reg : GPR) (a b c d e f g i) : w.regs.get reg = v.regs.get reg :=
    reduced.saved reg a b c d e f g i
  have wSP := (unchanged .rsp (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans vSP
  have wOut := (unchanged .rbx (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans (loaded.2.2.2.1.trans state.output)
  have wVerdict := (unchanged .rbp (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans (loaded.2.2.2.2.1.trans state.verdict)
  have wMem := reduced.mem.trans loaded.2.1
  have eq := compare_point w reduced.live
  have compare := path_replay decision_sites.2.1 wPC ((seen.append reduce).keeps_code root (h.code .verify))
    ⟨root.code,root.separate⟩ (h.stack_grants 544 (by decide) wSP _ (compare_access w reduced.live)) eq.live
  have xPC : x.rip = s.rip + 0x44f#64 := by rw [eq.pc, wPC, BitVec.add_assoc]; rfl
  have flag : x.flags.zf = expected := by
    rw [eq.equal]
    apply Bool.eq_iff_iff.mpr
    rw [← correct]
    simp only [decide_eq_true_eq]
    rw [← words_value_injective.eq_iff, reduced.value, loaded.1, wMem, wSP, state.stack,
      ← point_slot_base s 480 32, ← point_slot_base s 544 32]
    change (localWord s u 480 % order = localWord s u 544) ↔ _
    rw [rAt]
  have result := set_result x eq.live (eq.result.trans wVerdict)
  have tail := flag_path_replay decision_sites.2.2
    (fun _ member => List.mem_singleton.mp member ▸ RegisterFlags.bit .rbp) xPC eq.live
    (((seen.append reduce).append (widen_replay compare)).keeps_code root (h.code .verify)) ⟨root.code,root.separate⟩
  refine ⟨t, _, (((widen_replay load).append reduce).append (widen_replay compare)).append tail,
    ⟨?_, result.2.2.2.2.2, result.2.2.1.trans (eq.stack.trans wSP),
      result.2.1.trans (eq.output.trans wOut), ?_, result.2.2.2.1.trans (eq.memory.trans wMem)⟩, ?_,
    ⟨v,w,x,⟨pc,state.stack,state.live⟩,⟨vPC,vSP,vLive⟩,⟨wPC,wSP,reduced.live⟩,
      ⟨xPC,eq.stack.trans wSP,eq.live⟩,vOrder,rfl⟩⟩
  · rw [result.2.2.2.2.1, xPC, BitVec.add_assoc]; rfl
  · rw [result.1, flag]
  · simp only [List.length_append, parent_trace_length, reducedTrace]
    have length (ops : List Instr) (s : Cpu) : (flagEvents ops s).length = ops.length := by
      induction ops generalizing s with
      | nil => rfl
      | cons x xs ih => simp [flagEvents, ih]
    simp only [length, load_count, compare_count]
    decide +kernel

theorem Entry.decide_point {s u : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (curve : CurveConstants s) (past : LinkedReplay (fullFamily s.rip) a s pre u)
    (pc : u.rip = s.rip + 0x3db#64) (state : ScalarState s u)
    {r : Nat} {expected : Bool} (rAt : localWord s u 544 = r)
    (correct : decide (localWord s u 480 % order = r) = expected) :
    ∃ t events, LinkedReplay (fullFamily s.rip) a u events t ∧ Decision s u t expected ∧ events.length ≤ 24 := by
  obtain ⟨t,events,replay,result,bound,_⟩ := h.decide_point_observed curve past pc state rAt correct
  exact ⟨t,events,replay,result,bound⟩

end
end Discv5.Imported.Secp256k1Verify.X86_64
