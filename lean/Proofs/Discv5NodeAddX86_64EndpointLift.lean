import Proofs.Discv5NodeAddX86_64EndpointEntry
import Equal.Discv5ENREndpointX86_64

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

def endpointAccess (e : Discv5.ENREndpoint.X86_64.Observation) : Access :=
  ⟨e.pc, e.width, e.read, e.write⟩

theorem endpoint_fetch_offset {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.ENREndpoint.X86_64.fetch base s = some i) :
    (s.rip - base).toNat ∈ Discv5.ENREndpoint.X86_64.offsets := by
  unfold Discv5.ENREndpoint.X86_64.fetch at fetched
  dsimp only at fetched
  split at fetched
  · assumption
  · contradiction

theorem endpoint_fetch_instruction {base : Address} {s : Cpu} {i : Instr}
    (loaded : Discv5.ENREndpoint.X86_64.ImageLoaded base s.mem)
    (fetched : Discv5.ENREndpoint.X86_64.fetch base s = some i) :
    i ∈ Discv5.ENREndpoint.X86_64.instructions := by
  unfold Discv5.ENREndpoint.X86_64.fetch at fetched
  dsimp only at fetched
  split at fetched
  case isTrue inside =>
    rw [loaded] at fetched
    have member : some i ∈ Discv5.ENREndpoint.X86_64.offsets.map
        (fun n => Discv5.ENREndpoint.X86_64.decode (Discv5.ENREndpoint.Image.x86_64.drop n)) :=
      List.mem_map.mpr ⟨_, inside, fetched⟩
    rw [Discv5.ENREndpoint.X86_64.decodedImage] at member
    obtain ⟨original, listed, same⟩ := List.mem_map.mp member
    exact Option.some.inj same ▸ listed
  case isFalse => contradiction

theorem endpoint_shape {s : Cpu} {i : Instr} (member : i ∈ Discv5.ENREndpoint.X86_64.instructions) :
    observe s i = endpointAccess (Discv5.ENREndpoint.X86_64.observe s i) := by
  simp only [Discv5.ENREndpoint.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem endpoint_site_position {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.ENREndpoint.X86_64.fetch (childPC base .endpoint) s = some i) :
    ∃ off : Nat, off ∈ Discv5.ENREndpoint.X86_64.offsets ∧ s.rip = childPC base .endpoint + BitVec.ofNat 64 off := by
  let off := (s.rip - childPC base .endpoint).toNat
  refine ⟨off, endpoint_fetch_offset fetched, ?_⟩
  change s.rip = childPC base .endpoint + BitVec.ofNat 64 (s.rip - childPC base .endpoint).toNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem relative_cancel (base delta off : Address) : base - delta + off - base = off - delta := by
  rw [BitVec.sub_eq_add_neg base delta, BitVec.add_comm base (-delta), BitVec.add_assoc, BitVec.add_comm base off, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  rw [BitVec.add_comm]
  exact (BitVec.sub_eq_add_neg off delta).symm

theorem endpoint_outer_fetch {base : Address} {s : Cpu} {i : Instr}
    (fetched : Discv5.ENREndpoint.X86_64.fetch (childPC base .endpoint) s = some i) : fetch base s = none := by
  obtain ⟨off, member, pc⟩ := endpoint_site_position fetched
  have delta : childPC base .endpoint + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off - 1840#64 := by
    simpa [childPC, childOffset] using relative_cancel base 1840#64 (BitVec.ofNat 64 off)
  have absent : ∀ j ∈ Discv5.ENREndpoint.X86_64.offsets,
      (BitVec.ofNat 64 j - 1840#64).toNat ∉ offsets := by decide +kernel
  unfold fetch
  rw [pc, delta, if_neg (absent off member)]

theorem inline_endpoint {g : Grants} {initial s0 s t : Cpu} {events : List Discv5.ENREndpoint.X86_64.Observation}
    (entry : Entry g initial enr) (childEntry : Discv5.ENREndpoint.X86_64.Entry (endpointGrants g) s0)
    (base : s0.rip = childPC initial.rip .endpoint)
    (run : Discv5.ENREndpoint.X86_64.Replay s0.rip (Discv5.ENREndpoint.X86_64.continuation s0) s events t)
    (image : Discv5.ENREndpoint.X86_64.ImageLoaded s0.rip s.mem)
    (allowed : ∀ event ∈ events, Discv5.ENREndpoint.X86_64.Granted (endpointGrants g) s0 event) :
    Replay initial.rip (continuation initial) s (events.map endpointAccess) t := by
  induction run with
  | done => exact .done _
  | @next current final instruction tail live running fetched rest ih =>
    have fetched' : Discv5.ENREndpoint.X86_64.fetch (childPC initial.rip .endpoint) current = some instruction := by
      simpa only [base] using fetched
    obtain ⟨off, member, pc⟩ := endpoint_site_position fetched'
    have region : childCode initial .endpoint ∈ codeRegions initial := by simp [codeRegions]
    have bound : ∀ j ∈ Discv5.ENREndpoint.X86_64.offsets, j < Discv5.ENREndpoint.Image.x86_64.length := by decide +kernel
    have within : (childCode initial .endpoint).Contains current.rip := by
      rw [pc]
      exact offset_in (entry.codeValid _ region) (bound off member)
    have away : current.rip ≠ continuation initial := fun hit =>
      entry.returnOutside _ region (hit ▸ within)
    have outer := endpoint_outer_fetch fetched'
    have native : linkedFetch initial.rip current = some instruction := by
      simp [linkedFetch, outer, fetched']
    have grant := allowed _ (List.mem_cons_self ..)
    have one : Discv5.ENREndpoint.X86_64.Replay s0.rip (Discv5.ENREndpoint.X86_64.continuation s0)
        current [Discv5.ENREndpoint.X86_64.observe current instruction] (step instruction current) :=
      .next live running fetched (.done _)
    have nextImage := one.loaded childEntry image (by simpa using grant)
    have tailAllowed : ∀ event ∈ tail, Discv5.ENREndpoint.X86_64.Granted (endpointGrants g) s0 event :=
      fun event mem => allowed event (List.mem_cons_of_mem _ mem)
    have lifted := ih nextImage tailAllowed
    have nativeStep := Replay.next live away native lifted
    rw [endpoint_shape (endpoint_fetch_instruction image fetched)] at nativeStep
    simpa only [List.map_cons] using nativeStep

theorem endpoint_completed {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    ∃ t,
      Discv5.ENREndpoint.X86_64.Run (endpointCallState s) t ∧
      Replay s.rip (continuation s) (endpointCallState s)
        ((Discv5.ENREndpoint.X86_64.fullTrace (endpointCallState s)).map endpointAccess) t := by
  have childEntry := endpoint_entry entry
  have childEqual := X86_64.discv5_enr_endpoint.equal
  obtain ⟨t, events, completed, _, _, _⟩ := childEqual.termination (endpointGrants g) _ childEntry
  have trace := (Discv5.ENREndpoint.X86_64.expected_completed childEntry completed).2
  subst events
  have safety := childEqual.memorySafety (endpointGrants g) _ _ _ childEntry completed
  have abi := childEqual.abi (endpointGrants g) _ _ _ childEntry completed
  have result := (childEqual.reference (endpointGrants g) _ _ _ childEntry completed).1
  have run : Discv5.ENREndpoint.X86_64.Run (endpointCallState s) t :=
    ⟨completed, safety.2, abi.1, abi.2.2, result⟩
  have allowed := safety.1
  have path := inline_endpoint entry childEntry (endpoint_call_registers s).2.2.2
    run.1.1 childEntry.loaded allowed
  exact ⟨t, run, path⟩

theorem endpoint_result_outside {g : Grants} {s t : Cpu} (entry : Entry g s enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState s) t)
    {p : Address} (outside : ¬(stack s).Contains p) : t.mem.read p = s.mem.read p := by
  have output : ¬(Discv5.ENREndpoint.X86_64.output (endpointCallState s)).Contains p := by
    rw [(endpoint_regions s).2.2.1]
    exact fun hit => outside ((stack_slice_nat entry (offset := 88) (width := 32) (by omega) (by omega)).2 _ hit)
  exact (run.2.1 p output).trans (endpoint_mem_outside entry outside)

theorem endpoint_return_cursor {g : Grants} {s t : Cpu} (entry : Entry g s enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState s) t) :
    Cursor s ⟨13, by decide⟩ t := by
  constructor
  · exact run.1.2.1.trans (endpoint_call_return s)
  · exact run.1.2.2
  · change memoryImage s.rip t.mem = Image.x86_64
    have loaded := entry.ownImage
    change memoryImage s.rip s.mem = Image.x86_64 at loaded
    rw [← loaded]
    unfold memoryImage
    apply List.map_congr_left
    intro i inRange
    rw [endpoint_result_outside entry run]
    intro inStack
    have member : callerCode s ∈ codeRegions s := by simp [codeRegions]
    have ne : callerCode s ≠ stack s := by
      intro eq
      have h := congrArg Region.size eq
      change 449 = 192 at h
      omega
    exact entry.stackSeparate (callerCode s) (List.mem_append_right _ member) ne _ inStack
      (offset_in (entry.codeValid _ member) (List.mem_range.mp inRange))

theorem endpoint_return_registers (s t : Cpu)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState s) t) :
    t.regs.r15 = s.regs.rdi ∧ t.regs.rbx = s.regs.rsi ∧ t.regs.rbp = s.regs.rdx := by
  have keep := run.2.2.1
  have a := congrArg (fun q : Cpu => q.regs.r15) keep
  have b := congrArg (fun q : Cpu => q.regs.rbx) keep
  have c := congrArg (fun q : Cpu => q.regs.rbp) keep
  change t.regs.r15 = (setup5 s).regs.r15 at a
  change t.regs.rbx = (setup5 s).regs.rbx at b
  change t.regs.rbp = (setup5 s).regs.rbp at c
  exact ⟨a.trans (setup_registers s).1, b.trans (setup_registers s).2.1,
    c.trans (setup_registers s).2.2.1⟩

theorem endpoint_return_state {g : Grants} {s t : Cpu} (entry : Entry g s enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState s) t) :
    t.mem.readSize .q (scratchBase s + 8#64) = stateBase s := by
  unfold stateBase
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply endpoint_result_outside entry run
  intro stackHit
  have member : scratch s ∈ readRegions s := by simp [readRegions]
  have ne : scratch s ≠ stack s := by
    intro eq
    have h := congrArg Region.size eq
    change 32 = 192 at h
    omega
  apply entry.stackSeparate (scratch s) (List.mem_append_left _ member) ne _ stackHit
  rw [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  exact offset_in (entry.readValid _ member) (show 8 + i < 32 by omega)

end Discv5.NodeAdd.X86_64
