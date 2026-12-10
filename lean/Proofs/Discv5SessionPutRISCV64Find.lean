import Proofs.Discv5SessionPutRISCV64PublicSelection
import Proofs.Discv5SessionPutRISCV64FindEntry
import Proofs.Discv5SessionPutRISCV64FindStep

namespace Discv5.SessionPut.RISCV64

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.SessionFind (slotCount slotSize qualifies search reference)
open Discv5.SessionFind.RISCV64 (slotAddress statePointer resultAddress slotData request endpointBytes)

theorem result_eq_of_matches {p : Placement} {s t : Machine}
    (tab : Discv5.SessionFind.RISCV64.table p t = Discv5.SessionFind.RISCV64.table p s)
    (matching : ∀ i < slotCount,
      qualifies (request p t) (endpointBytes p t) (slotData p t i) =
        qualifies (request p s) (endpointBytes p s) (slotData p s i)) :
    resultAddress p t = resultAddress p s := by
  have searchEq := search_eq_of_matches (i := 0) (n := slotCount) (by omega) matching
  unfold resultAddress reference
  rw [tab, searchEq]

theorem find_data_agrees {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (ready : Prepared p s base (preparedArguments p s base)) :
    let t := findEntryState p s base
    (∀ i < slotCount, (slotData p t i).marker = (slotData p s i).marker ∧
      (∀ j < 32, (slotData p t i).identifier j = (slotData p s i).identifier j) ∧
      (∀ j < 32, (slotData p t i).endpoint j = (slotData p s i).endpoint j)) ∧
    (∀ j < 32, request p t j = request p s j ∧ endpointBytes p t j = endpointBytes p s j) := by
  let t := findEntryState p s base
  obtain ⟨sr, nr, er, state⟩ := find_inputs entry ready
  have tab : table p t = table p s := congrArg (· + 0x30db0#64) state
  have slots (i : Nat) (fit : i < slotCount) :
      (slotData p t i).marker = (slotData p s i).marker ∧
      (∀ j < 32, (slotData p t i).identifier j = (slotData p s i).identifier j) ∧
      (∀ j < 32, (slotData p t i).endpoint j = (slotData p s i).endpoint j) := by
    unfold slotData
    rw [show Discv5.SessionFind.RISCV64.table p t = _ from tab]
    refine ⟨?_, ?_, ?_⟩
    · apply Discv5.SessionFind.RISCV64.mappedBytes_equal
      intro j hj
      exact find_data_byte entry ready (.inr (.inr (.inl (table_field entry fit
        (offset := 64) (width := 8) (by decide) j hj))))
    · intro j hj
      exact find_data_byte entry ready (.inr (.inr (.inl (table_field entry fit
        (offset := 0) (width := 32) (by decide) j hj))))
    · intro j hj
      exact find_data_byte entry ready (.inr (.inr (.inl (table_field entry fit
        (offset := 32) (width := 32) (by decide) j hj))))
  have queries (j : Nat) (fit : j < 32) :
      request p t j = request p s j ∧ endpointBytes p t j = endpointBytes p s j := by
    unfold request endpointBytes
    rw [show Discv5.SessionFind.RISCV64.needle t = _ from nr,
      show Discv5.SessionFind.RISCV64.endpoint t = _ from er]
    exact ⟨find_data_byte entry ready (.inr (.inr (.inr (.inl
        (Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.needleValid j fit))))),
      find_data_byte entry ready (.inr (.inr (.inr (.inr
        (Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ entry.endpointValid j fit)))))⟩
  exact ⟨slots, queries⟩

theorem find_result_agrees {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (ready : Prepared p s base (preparedArguments p s base)) :
    resultAddress p (findEntryState p s base) = resultAddress p s := by
  let t := findEntryState p s base
  have input := find_inputs entry ready
  have tab : table p t = table p s := congrArg (· + 0x30db0#64) input.2.2.2
  obtain ⟨slots, queries⟩ := find_data_agrees entry ready
  have matching (i : Nat) (fit : i < slotCount) :
      qualifies (request p t) (endpointBytes p t) (slotData p t i) =
        qualifies (request p s) (endpointBytes p s) (slotData p s i) := by
    obtain ⟨mark, id, ep⟩ := slots i fit
    have eqId := compare_word_eq id (fun j fit => (queries j fit).1)
    have eqEp := compare_word_eq ep (fun j fit => (queries j fit).2)
    simp only [t, qualifies, Discv5.SessionFind.identifierSize, Discv5.SessionFind.endpointSize, mark, eqId, eqEp]
  exact result_eq_of_matches (show Discv5.SessionFind.RISCV64.table p t = _ from tab) matching

structure Found (p : Placement) (s : Machine) (base : Address) (t : Machine) : Prop where
  cursor : Cursor p s base 18 t
  result : t.regs.get? .x10 = some (resultAddress p s)
  stack : t.regs.get? .x2 = some (localStack s).base
  scratch : t.regs.get? .x26 = some (RISCV64.scratch s)
  needle : t.regs.get? .x9 = some (RISCV64.needle s)
  endpoint : t.regs.get? .x18 = some (RISCV64.endpoint s)
  writeKey : t.regs.get? .x19 = some (RISCV64.writeKey s)
  readKey : t.regs.get? .x20 = some (RISCV64.readKey s)
  data : ∀ a, (InputCode base a ∨ Discv5.SessionFind.RISCV64.InputData p s a) →
    (view p t).byteAt a = (view p s).byteAt a
  savedPair : ∀ r, r = .x24 ∨ r = .x25 → t.regs.get? r = s.regs.get? r
  localMemory : ∀ a, (localStack s).Contains a →
    t.mem[(p.physical a).toNat]? = (spillState p s base 11).mem[(p.physical a).toNat]?

private theorem find_granted {p : Placement} {s : Machine} {base : Address} {e : Access}
    (entry : Entry p s base) (ready : Prepared p s base (preparedArguments p s base))
    (grant : Discv5.SessionFind.RISCV64.Granted p (findEntryState p s base) (findTarget base) e) :
    Granted p s base e := by
  let child := findEntryState p s base
  obtain ⟨sr, nr, er, state⟩ := find_inputs entry ready
  have tab : table p child = table p s := congrArg (· + 0x30db0#64) state
  have input (a : Address) (data : Discv5.SessionFind.RISCV64.InputData p child a) : Readable p s a := by
    unfold Discv5.SessionFind.RISCV64.InputData Discv5.SessionFind.RISCV64.DataBytes at data
    rcases data with context | data | id | ep
    · have same : contextLoan child = contextLoan s := congrArg (fun a => (⟨a + 8#64, 8⟩ : Region)) sr
      exact .inl (.inl (same ▸ context))
    · have same : tableLoan p child = tableLoan p s := congrArg (fun a => (⟨a, 28672⟩ : Region)) tab
      exact .inr (.inl (same ▸ data))
    · have same : needleLoan child = needleLoan s := congrArg (fun a => (⟨a, 32⟩ : Region)) nr
      exact .inl (.inr (.inr (.inl (same ▸ id))))
    · have same : endpointLoan child = endpointLoan s := congrArg (fun a => (⟨a, 32⟩ : Region)) er
      exact .inl (.inr (.inr (.inr (.inl (same ▸ ep)))))
  refine ⟨?_, ?_, ?_⟩
  · intro f member
    obtain ⟨width, granted⟩ := grant.1 f member
    refine ⟨width, fun i hi => ?_⟩
    obtain ⟨code, exec⟩ := granted i hi
    have h : InputCode base (f.1 + BitVec.ofNat 64 i) := code.elim (fun x => .inr (.inl x))
      (fun x => .inr (.inr (.inl x)))
    exact ⟨h, exec, entry.platform.ordinary _ (.inl h)⟩
  · intro a w seen i hi
    obtain ⟨readable, perm⟩ := grant.2.1 a w seen i hi
    have h : Readable p s (a + BitVec.ofNat 64 i) := readable.elim (input _)
      (fun st => .inr (.inr (find_stack_inside ready st)))
    exact ⟨h, perm, entry.platform.ordinary _ (.inr (.inl h))⟩
  · intro a w seen i hi
    obtain ⟨writable, perm, ram⟩ := grant.2.2 a w seen i hi
    exact ⟨.inr (find_stack_inside ready writable), perm, ram⟩

def lookupTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  event base 17 :: Discv5.SessionFind.RISCV64.fullTrace p (findEntryState p s base) (findTarget base)

theorem invoke_find {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (ready : Prepared p s base (preparedArguments p s base)) :
    ∃ t trace, PatchSegment p s base (preparedArguments p s base) trace t ∧
      trace.length ≤ 153383 ∧ GrantedTrace p s base trace ∧ trace = lookupTrace p s base ∧ Found p s base t := by
  let child := findEntryState p s base
  have ce := find_entry entry ready
  have contract := RISCV64.discv5_session_find.equal
  obtain ⟨t, events, completed, bound, _⟩ := contract.termination p child (findTarget base) ce
  have back : link child = findResume base := find_link
  have first := (find_call entry ready).1
  have scan : Discv5.SessionFind.RISCV64.Replay (findTarget base) (findResume base) child events t :=
    back ▸ completed.1
  have guarantees := contract.memorySafety p child t (findTarget base) events ce completed
  have abi := contract.abi p child t (findTarget base) events ce completed
  have childFrame := (find_call entry ready).2
  have outside {a : Address} (avoid : ∀ b, (Discv5.SessionFind.RISCV64.stack child).Contains b →
      p.physical a ≠ p.physical b) :
      t.mem[(p.physical a).toNat]? = child.mem[(p.physical a).toNat]? :=
    guarantees.2 _ (fun ⟨b, loan, eq⟩ => avoid b loan eq)
  have lookupGranted : GrantedTrace p s base events :=
    fun e listed => find_granted entry ready (guarantees.1 e listed)
  have eventsEq := (Discv5.SessionFind.RISCV64.verified_completed RISCV64.discv5_equal.equal ce completed).2
  have aligned : AlignedWords events := eventsEq.symm ▸ find_aligned_words ce
  obtain ⟨native, frame⟩ := find_segment entry childFrame scan lookupGranted aligned
  have registers (r : Register) (h : r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x1) :
      child.regs.get? r = (preparedArguments p s base).regs.get? r := by
    unfold child findEntryState linkedCall prepared
    rw [read_put_other _ _ _ _ h.1, read_put_other _ _ _ _ h.2.2,
      read_put_other _ _ _ _ h.2.1, read_put_other _ _ _ _ h.2.1]
  refine ⟨t, _, first.append native, ?_, ?_, ?_, ?_⟩
  · simp
    omega
  · exact (grant_pure entry 17 rfl rfl).append lookupGranted
  · exact congrArg (event base 17 :: ·) eventsEq
  · refine ⟨⟨frame, ?_⟩, ?_, (abi.2.1.trans ((registers .x2 (by decide)).trans ready.stack)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change t.regs.get? .PC = some (findResume base)
      exact completed.2.trans (congrArg some back)
    · exact (contract.reference p child t (findTarget base) events ce completed).trans
        (congrArg some (find_result_agrees entry ready))
    · exact (abi.2.2.1 11 (by decide)).trans ((registers .x26 (by decide)).trans ready.savedScratch)
    · exact (abi.2.2.1 2 (by decide)).trans ((registers .x9 (by decide)).trans ready.savedNeedle)
    · exact (abi.2.2.1 3 (by decide)).trans ((registers .x18 (by decide)).trans ready.savedEndpoint)
    · exact (abi.2.2.1 4 (by decide)).trans ((registers .x19 (by decide)).trans ready.savedWrite)
    · exact (abi.2.2.1 5 (by decide)).trans ((registers .x20 (by decide)).trans ready.savedRead)
    · intro a used
      have data := outside (fun b childStack => stack_physical_apart entry used (find_stack_inside ready childStack))
      exact (view_byte_from_memory p child t a data).trans (find_data_byte entry ready used)
    · intro r held
      rcases held with rfl | rfl
      · exact (abi.2.2.1 9 (by decide)).trans ((registers .x24 (by decide)).trans
          (prepared_saved_pair p s base .x24 (.inl rfl)))
      · exact (abi.2.2.1 10 (by decide)).trans ((registers .x25 (by decide)).trans
          (prepared_saved_pair p s base .x25 (.inr rfl)))
    · intro a localAddr
      have data := outside (fun b childStack => by
        have full := find_stack_inside ready childStack
        intro alias
        have same := entry.platform.distinct a b (.inr (localStack_inside entry localAddr)) (.inr full) alias
        subst b
        have h := entry.stackLower
        rw [find_stack_shape ready] at childStack
        change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat + 112 at childStack
        change (localStack s).base.toNat ≤ a.toNat ∧ a.toNat < (localStack s).base.toNat + 112 at localAddr
        rw [stack_nat entry] at childStack
        rw [localStack_nat entry] at localAddr
        omega)
      have mem := (linked_memory base 17 (preparedArguments p s base) (findTarget base) (findResume base)).trans ready.memory
      exact data.trans (congrArg (fun m => m[(p.physical a).toNat]?) mem)

end Discv5.SessionPut.RISCV64
