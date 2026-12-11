import Proofs.Discv5NodeAddRISCV64FindScalar
import Proofs.Discv5NodeAddRISCV64StackDepthPath
import Proofs.Discv5NodeFindRISCV64Run

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.NodeFind.RISCV64 (event prepareTrace spillsTrace spillSlot restoreTrace restorePC exitTrace
  scanTrace probeTrace compareEvents observe)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem find_depth_mark {start offset : Address} (e : Discv5.NodeFind.RISCV64.Access)
    (pc : e.pc = start + offset) :
    stackDeltaAt start (start + 114#64) (findAccess e) =
      (if offset = 0#64 then -112#64 else if offset = 114#64 then 112#64 else 0#64) := by
  unfold stackDeltaAt
  change (if e.pc = start then _ else if e.pc = start + 114#64 then _ else _) = _
  have zero : e.pc = start ↔ offset = 0#64 := by
    rw [pc]
    conv => lhs; rhs; rw [← BitVec.add_zero start]
    rw [BitVec.add_right_inj]
  have endOffset : e.pc = start + 114#64 ↔ offset = 114#64 := by
    rw [pc,BitVec.add_right_inj]
  simp only [zero,endOffset]

private theorem find_instruction_delta (base : Address) (i : Fin 49) (addr : Address) :
    findDelta base (findAccess (event (childPC base .find) i addr)) =
      (if (Discv5.NodeFind.RISCV64.siteAt i).offset = 0 then -112#64
        else if (Discv5.NodeFind.RISCV64.siteAt i).offset = 114 then 112#64 else 0#64) := by
  unfold findDelta
  rw [find_depth_mark _ (show (event (childPC base .find) i addr).pc =
    childPC base .find + BitVec.ofNat 64 (Discv5.NodeFind.RISCV64.siteAt i).offset from rfl)]
  have bounded : (Discv5.NodeFind.RISCV64.siteAt i).offset < 120 := by decide +revert +kernel
  have val : (BitVec.ofNat 64 (Discv5.NodeFind.RISCV64.siteAt i).offset).toNat =
      (Discv5.NodeFind.RISCV64.siteAt i).offset := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have eqZero : BitVec.ofNat 64 (Discv5.NodeFind.RISCV64.siteAt i).offset = 0#64 ↔
      (Discv5.NodeFind.RISCV64.siteAt i).offset = 0 := by
    constructor
    · intro same; simpa only [val] using congrArg BitVec.toNat same
    · intro same; rw [same]
  have eqEnd : BitVec.ofNat 64 (Discv5.NodeFind.RISCV64.siteAt i).offset = 114#64 ↔
      (Discv5.NodeFind.RISCV64.siteAt i).offset = 114 := by
    constructor
    · intro same; simpa only [val] using congrArg BitVec.toNat same
    · intro same; rw [same]
  simp only [eqZero,eqEnd]

private theorem find_observed_alignment (pc : Address) (site : Discv5.LogDistance.RISCV64.Site)
    (addr : Address) (aligned : (site.scalar matches .LOAD (_,_,_,_,8) | .STORE (_,_,_,8)) → addr.toNat % 8 = 0) :
    WordEventAligned (findAccess (observe pc site addr)) := by
  constructor
  · intro a read
    cases h : site.scalar <;> simp [findAccess,observe,h] at read
    case LOAD args =>
      obtain ⟨imm,src,dst,signed,width⟩ := args
      obtain ⟨rfl,bits⟩ := read
      change Int.toNat width = 8 at bits
      have eight : width = 8 := by
        cases width with
        | ofNat n => exact congrArg Int.ofNat bits
        | negSucc n => contradiction
      subst width
      exact aligned (by simp [h])
  · intro a write
    cases h : site.scalar <;> simp [findAccess,observe,h] at write
    case STORE args =>
      obtain ⟨imm,src,dst,width⟩ := args
      obtain ⟨rfl,bits⟩ := write
      change Int.toNat width = 8 at bits
      have eight : width = 8 := by
        cases width with
        | ofNat n => exact congrArg Int.ofNat bits
        | negSucc n => contradiction
      subst width
      exact aligned (by simp [h])

private theorem find_compare_events (base a b : Address) (n : Nat)
    {e : Discv5.Model.ByteEqual.RISCV64.Observation}
    (member : e ∈ Discv5.Model.ByteEqual.RISCV64.callTrace (Discv5.NodeFind.RISCV64.target (childPC base .find)) a b n) :
    findDelta base (findAccess (Discv5.NodeFind.RISCV64.childAccess e)) = 0#64 ∧
    WordEventAligned (findAccess (Discv5.NodeFind.RISCV64.childAccess e)) := by
  open Discv5.Model.ByteEqual.RISCV64 in
  have good (site : Fin 12) (data : Option Address) :
      findDelta base (findAccess (Discv5.NodeFind.RISCV64.childAccess
        (observationAt (Discv5.NodeFind.RISCV64.target (childPC base .find)) (Discv5.Model.ByteEqual.RISCV64.siteAt site) data))) = 0#64 ∧
      WordEventAligned (findAccess (Discv5.NodeFind.RISCV64.childAccess
        (observationAt (Discv5.NodeFind.RISCV64.target (childPC base .find)) (Discv5.Model.ByteEqual.RISCV64.siteAt site) data))) := by
    constructor
    · unfold findDelta
      rw [find_depth_mark _ (offset := BitVec.ofNat 64 (Discv5.Model.ByteEqual.RISCV64.siteAt site).offset - 6832#64)]
      · have test : ∀ i : Fin 12,
            (BitVec.ofNat 64 (Discv5.Model.ByteEqual.RISCV64.siteAt i).offset - 6832#64 ≠ 0#64) ∧
            (BitVec.ofNat 64 (Discv5.Model.ByteEqual.RISCV64.siteAt i).offset - 6832#64 ≠ 114#64) := by decide +kernel
        simp only [if_neg (test site).1,if_neg (test site).2]
      · change childPC base .find - 6832#64 + BitVec.ofNat 64 (Discv5.Model.ByteEqual.RISCV64.siteAt site).offset = _
        rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc,
          BitVec.add_comm (-6832#64)]
    · cases data <;> constructor <;> intro addr seen <;>
        simp [findAccess,Discv5.NodeFind.RISCV64.childAccess,observationAt] at seen
  open Discv5.Model.ByteEqual.RISCV64 in
  have loop (n : Nat) (a b : Address) (listed : e ∈ loopTrace (Discv5.NodeFind.RISCV64.target (childPC base .find)) a b n) :
      findDelta base (findAccess (Discv5.NodeFind.RISCV64.childAccess e)) = 0#64 ∧
        WordEventAligned (findAccess (Discv5.NodeFind.RISCV64.childAccess e)) := by
    induction n generalizing a b with
    | zero =>
      simp only [loopTrace,returnTrace,List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with rfl | rfl | rfl
      · exact good 1 _
      · exact good 10 _
      · exact good 11 _
    | succ n ih =>
      rw [loopTrace] at listed
      rcases List.mem_append.mp listed with head | tail
      · simp only [roundTrace,List.mem_cons,List.not_mem_nil,or_false] at head
        rcases head with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact good 1 _
        · exact good 2 _
        · exact good 3 _
        · exact good 4 _
        · exact good 5 _
        · exact good 6 _
        · exact good 7 _
        · exact good 8 _
        · exact good 9 _
      · exact ih _ _ tail
  rcases List.mem_cons.mp member with rfl | tail
  · exact good 0 _
  · exact loop n a b tail

private theorem find_scan_events {p : Placement} {initial : Machine} {base : Address}
    (index fuel : Nat) {e : Discv5.NodeFind.RISCV64.Access}
    (member : e ∈ scanTrace p initial (childPC base .find) index fuel) :
    findDelta base (findAccess e) = 0#64 ∧ WordEventAligned (findAccess e) := by
  have plain (i : Fin 49) (address : Address)
      (offset : (Discv5.NodeFind.RISCV64.siteAt i).offset ≠ 0 ∧
        (Discv5.NodeFind.RISCV64.siteAt i).offset ≠ 114)
      (width : ¬ ((Discv5.NodeFind.RISCV64.siteAt i).scalar matches .LOAD (_,_,_,_,8) | .STORE (_,_,_,8))) :
      findDelta base (findAccess (event (childPC base .find) i address)) = 0#64 ∧
        WordEventAligned (findAccess (event (childPC base .find) i address)) := by
    refine ⟨?_,find_observed_alignment _ _ _ (fun impossible => (width impossible).elim)⟩
    rw [find_instruction_delta,if_neg offset.1,if_neg offset.2]
  induction fuel generalizing index with
  | zero =>
    have same := List.mem_singleton.mp member
    subst e
    exact plain 33 _ (by decide +kernel) (by decide +kernel)
  | succ n ih =>
    unfold scanTrace at member
    rcases List.mem_append.mp member with probe | advance
    · unfold probeTrace at probe
      rcases List.mem_append.mp probe with marker | maybe
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at marker
        rcases marker with rfl | rfl
        · exact plain 21 _ (by decide +kernel) (by decide +kernel)
        · exact plain 22 _ (by decide +kernel) (by decide +kernel)
      · split at maybe
        · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at maybe
          rcases maybe with (((rfl | rfl | rfl | rfl) | called) | rfl)
          · exact plain 23 _ (by decide +kernel) (by decide +kernel)
          · exact plain 24 _ (by decide +kernel) (by decide +kernel)
          · exact plain 25 _ (by decide +kernel) (by decide +kernel)
          · exact plain 26 _ (by decide +kernel) (by decide +kernel)
          · obtain ⟨leaf,seen,rfl⟩ := List.mem_map.mp called
            exact find_compare_events _ _ _ _ seen
          · exact plain 27 _ (by decide +kernel) (by decide +kernel)
        · contradiction
    · split at advance
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at advance
        rcases advance with rfl | rfl
        · exact plain 28 _ (by decide +kernel) (by decide +kernel)
        · exact plain 29 _ (by decide +kernel) (by decide +kernel)
      · rcases List.mem_append.mp advance with step | tail
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at step
          rcases step with rfl | rfl | rfl
          · exact plain 30 _ (by decide +kernel) (by decide +kernel)
          · exact plain 31 _ (by decide +kernel) (by decide +kernel)
          · exact plain 32 _ (by decide +kernel) (by decide +kernel)
        · exact ih _ tail

private theorem find_spills {p : Placement} {s : Machine} {base : Address}
    (entry : Discv5.NodeFind.RISCV64.Entry p s (childPC base .find)) (n : Nat) (fit : n ≤ 13) :
    StackDepthPath (findDelta base) 144 ((spillsTrace s (childPC base .find) n fit).map findAccess) 256 ∧
    (∀ e ∈ spillsTrace s (childPC base .find) n fit, WordEventAligned (findAccess e)) := by
  induction n with
  | zero =>
    have shift : findDelta base (findAccess (event (childPC base .find) 0)) = -112#64 :=
      (find_instruction_delta base 0 0).trans rfl
    refine ⟨.next (by decide) (by rw [shift]; decide) (.done (by decide)),?_⟩
    intro e member
    rw [List.mem_singleton.mp member]
    exact word_event_pure rfl rfl
  | succ n ih =>
    obtain ⟨before,aligned⟩ := ih (by omega)
    let i : Fin 49 := ⟨n+1,by omega⟩
    obtain ⟨offset,_,opcode⟩ := Discv5.NodeFind.RISCV64.spill_opcode n (by omega) i rfl
    have shift : findDelta base (findAccess (event (childPC base .find) i (spillSlot s n))) = 0#64 := by
      rw [find_instruction_delta,offset,if_neg (by omega),if_neg (by omega)]
    have after : StackDepthPath (findDelta base) 256
        [findAccess (event (childPC base .find) i (spillSlot s n))] 256 :=
      .fixed (by decide) (fun e seen => (List.mem_singleton.mp seen).symm ▸ shift)
    change StackDepthPath (findDelta base) 144
      ((spillsTrace s (childPC base .find) n (by omega) ++
        [event (childPC base .find) i (spillSlot s n)]).map findAccess) 256 ∧ _
    refine ⟨by rw [List.map_append]; exact before.append after,?_⟩
    intro e member
    change e ∈ spillsTrace s (childPC base .find) n (by omega) ++
      [event (childPC base .find) i (spillSlot s n)] at member
    rcases List.mem_append.mp member with earlier | last
    · exact aligned e earlier
    · rw [List.mem_singleton.mp last]
      exact find_observed_alignment _ _ _ (fun _ => (Discv5.NodeFind.RISCV64.spill_slot entry n (by omega)).2)

private theorem find_restores {p : Placement} {s : Machine} {base : Address}
    (entry : Discv5.NodeFind.RISCV64.Entry p s (childPC base .find)) :
    ∀ e ∈ restoreTrace s (childPC base .find) 13 (by decide),
      findDelta base (findAccess e) = 0#64 ∧ WordEventAligned (findAccess e) := by
  intro e member
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp member
  let i : Fin 49 := ⟨34 + n,by have := n.isLt; omega⟩
  obtain ⟨offset,_,_⟩ := Discv5.NodeFind.RISCV64.restore_opcode n.val n.isLt i rfl
  have pc : Discv5.NodeFind.RISCV64.restorePC (childPC base .find) n = Discv5.NodeFind.RISCV64.sitePC (childPC base .find) i := by
    unfold Discv5.NodeFind.RISCV64.restorePC Discv5.NodeFind.RISCV64.sitePC
    rw [offset]
  rw [pc]
  change findDelta base (findAccess (event (childPC base .find) i (spillSlot s n))) = 0#64 ∧ _
  refine ⟨?_,find_observed_alignment _ _ _ (fun _ => (Discv5.NodeFind.RISCV64.spill_slot entry n n.isLt).2)⟩
  rw [find_instruction_delta,offset,if_neg (by have := n.isLt; omega),if_neg (by have := n.isLt; omega)]

private theorem find_prepared_plan {p : Placement} {s : Machine} {base : Address}
    (entry : Discv5.NodeFind.RISCV64.Entry p s (childPC base .find)) :
    StackDepthPath (findDelta base) 144 ((prepareTrace s (childPC base .find)).map findAccess) 256 ∧
    (∀ e ∈ prepareTrace s (childPC base .find), WordEventAligned (findAccess e)) := by
  obtain ⟨spills,spillsAligned⟩ := find_spills entry 13 (by decide)
  constructor
  · unfold prepareTrace
    rw [List.map_append]
    apply spills.append
    apply StackDepthPath.fixed (by decide)
    intro e inside
    simp only [List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at inside
    obtain ⟨raw,seen,rfl⟩ := inside
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [find_instruction_delta] <;> decide +kernel
  · intro e inside
    unfold prepareTrace at inside
    rcases List.mem_append.mp inside with prologue | setup
    · exact spillsAligned e prologue
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at setup
      rcases setup with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact word_event_pure rfl rfl
      · exact word_event_pure rfl rfl
      · exact find_observed_alignment _ _ _ (fun _ => entry.contextAligned)
      · exact word_event_pure rfl rfl
      · exact word_event_pure rfl rfl
      · exact word_event_pure rfl rfl
      · exact word_event_pure rfl rfl

private theorem find_exit_plan {p : Placement} {s : Machine} {base : Address}
    (entry : Discv5.NodeFind.RISCV64.Entry p s (childPC base .find)) :
    StackDepthPath (findDelta base) 256 ((exitTrace s (childPC base .find)).map findAccess) 144 ∧
    (∀ e ∈ exitTrace s (childPC base .find), WordEventAligned (findAccess e)) := by
  constructor
  · unfold exitTrace
    rw [List.map_append]
    have still : StackDepthPath (findDelta base) 256
        ((restoreTrace s (childPC base .find) 13 (by decide)).map findAccess) 256 := by
      apply StackDepthPath.fixed (by decide)
      intro e present
      obtain ⟨raw,found,rfl⟩ := List.mem_map.mp present
      exact (find_restores entry _ found).1
    apply still.append
    have release : findDelta base (findAccess (event (childPC base .find) 47)) = 112#64 :=
      (find_instruction_delta base 47 0).trans rfl
    have returnDelta : findDelta base (findAccess (event (childPC base .find) 48)) = 0#64 :=
      (find_instruction_delta base 48 0).trans rfl
    change StackDepthPath (findDelta base) 256
      [findAccess (event (childPC base .find) 47),findAccess (event (childPC base .find) 48)] 144
    exact .next (m := 144) (by decide) (by rw [release]; decide)
      (.next (m := 144) (by decide) (by rw [returnDelta]; decide) (.done (by decide)))
  · intro e inside
    unfold exitTrace at inside
    rcases List.mem_append.mp inside with spilled | last
    · exact (find_restores entry _ spilled).2
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at last
      rcases last with rfl | rfl <;> exact word_event_pure rfl rfl

theorem find_trace_bounds {p : Placement} {s : Machine} {base : Address}
    (entry : Discv5.NodeFind.RISCV64.Entry p s (childPC base .find)) :
    let trace := Discv5.NodeFind.RISCV64.fullTrace p s (childPC base .find)
    StackDepthPath (findDelta base) 144 (trace.map findAccess) 144 ∧
    (∀ e ∈ trace, WordEventAligned (findAccess e)) := by
  obtain ⟨prepared,setup⟩ := find_prepared_plan entry
  obtain ⟨restored,exitAligned⟩ := find_exit_plan entry
  have body : StackDepthPath (findDelta base) 256
      ((scanTrace p s (childPC base .find) 0 Discv5.NodeFind.slotCount).map findAccess) 256 := by
    apply StackDepthPath.fixed (by decide)
    intro e inside
    obtain ⟨raw,seen,rfl⟩ := List.mem_map.mp inside
    exact (find_scan_events _ _ seen).1
  unfold Discv5.NodeFind.RISCV64.fullTrace
  refine ⟨by simp only [List.map_append]; exact (prepared.append body).append restored,?_⟩
  intro e inside
  rcases List.mem_append.mp inside with front | last
  · rcases List.mem_append.mp front with prepare | scan
    · exact setup e prepare
    · exact (find_scan_events _ _ scan).2
  · exact exitAligned e last

end Discv5.NodeAdd.RISCV64
