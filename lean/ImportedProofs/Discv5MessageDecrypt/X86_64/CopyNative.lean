import ImportedProofs.Discv5MessageDecrypt.X86_64.Native
import Proofs.Discv5CopyX86_64
import Equal.Discv5CopyX86_64

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.X86_64.Linked
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (decodeAt fetch_loaded loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.AES128CTR.X86_64


def copyChunks : List (Array UInt8) :=
  [#[0x48, 0x89, 0xd1], #[0xf3, 0xa4], #[0x48, 0x89, 0xf8], #[0xc3]]

def copyData (s : Cpu) : List DataAccess :=
  if s.regs.rcx = 0 then []
  else [⟨false, s.regs.rsi, 1⟩, ⟨true, s.regs.rdi, 1⟩]

def copyObserve (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  if i = Discv5.Copy.X86_64.copyBytes then some (copyData s) else ctrAccesses s i

private theorem copy_repeat (s : Cpu) (live : s.ms = none) (positive : s.regs.rcx ≠ 0) :
    step Discv5.Copy.X86_64.copyBytes s =
      {s with
        regs := {s.regs with
          rcx := s.regs.rcx - 1
          rdi := if s.flags.df then s.regs.rdi - 1 else s.regs.rdi + 1
          rsi := if s.flags.df then s.regs.rsi - 1 else s.regs.rsi + 1}
        mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)} := by
  have applies : repApplies .rep .movs = true := rfl
  cases h : s.flags.df
  · simpa only [h, Bool.false_eq_true, if_false] using Discv5.Copy.X86_64.iteration s live h positive
  · simp [Discv5.Copy.X86_64.copyBytes, step, Cpu.stopped, live, Op.lockIllegal, applies,
      RepPrefix.terminates, Regs.get, Regs.set, Cpu.readMem, Cpu.setReg, Cpu.setRip, Cpu.writeMem,
      stringIter, Value.writeView, Size.bytes, Mem.readSize, Mem.readN, Mem.writeSize, Mem.writeN, h]
    rw [if_neg (show s.regs.rcx ≠ 0#64 from positive)]
    simp only [BitVec.sub_eq_add_neg]
    rfl

private theorem copy_memory (s : Cpu) (m : Mem) (data : List DataAccess)
    (live : s.ms = none) (seen : copyData s = data) (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step Discv5.Copy.X86_64.copyBytes s).mem = effect.apply s.mem ∧
      step Discv5.Copy.X86_64.copyBytes {s with mem := m} = {step Discv5.Copy.X86_64.copyBytes s with mem := effect.apply m} := by
  by_cases zero : s.regs.rcx = 0
  · rw [Discv5.Copy.X86_64.iterationExit _ live zero, Discv5.Copy.X86_64.iterationExit _ (by exact live) (by exact zero)]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩
  · rw [copy_repeat _ live zero, copy_repeat _ (by exact live) (by exact zero)]
    simp only [copyData, if_neg zero] at seen
    subst data
    have sameByte : m.read s.regs.rsi = s.mem.read s.regs.rsi :=
      reads _ ⟨_, List.mem_cons_self, rfl, ⟨0, by exact Nat.zero_lt_succ 0, by simp⟩⟩
    refine ⟨.write .b s.regs.rdi (s.mem.read s.regs.rsi |>.setWidth 64), ?_, ?_, ?_⟩
    · intro p hit
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, hit⟩
    · simp [MemoryEffect.apply, Mem.writeSize, Size.bytes, Mem.writeN]
    · simp [MemoryEffect.apply, Mem.writeSize, Size.bytes, Mem.writeN, sameByte]

def copyFamily (base : Val) : Family Unit where
  bytes _ := copyChunks
  address _ := base
  decoder _ bs := Discv5.Copy.X86_64.decode bs.toList
  form _ i := CtrLocalForm i ∨ i = Discv5.Copy.X86_64.copyBytes
  observes _ := copyObserve
  observes_overlay _ s m i := by
    unfold copyObserve
    split
    · rfl
    · exact ctr_accesses_overlay s m i
  memory_effect {r i} form s m data live seen reads := by
    by_cases rep : i = Discv5.Copy.X86_64.copyBytes
    · subst i
      exact copy_memory s m data live (Option.some.inj (by simpa [copyObserve] using seen)) reads
    · exact (wrapperFamily base 0 0).memory_effect (r := ()) (form.resolve_right rep) s m data live
        (by simpa [copyObserve, rep] using seen) reads
  platform form s live := by
    rcases form with scalar | rfl
    · exact CtrLocalForm.platform scalar s live
    · by_cases zero : s.regs.rcx = 0
      · rw [Discv5.Copy.X86_64.iterationExit _ live zero]
        rfl
      · rw [copy_repeat _ live zero]
        rfl


theorem copyLoaded {s : Cpu} {base : Val}
    (image : Discv5.Copy.X86_64.ImageLoaded base s.mem) : loaded copyChunks base s := by
  intro j fits
  change j < 9 at fits
  have same := congrArg (fun bs : List UInt8 => bs[j]?) image
  have actual : (Discv5.Copy.X86_64.memoryImage base s.mem)[j]? =
      some (UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 j))) := by
    simp [Discv5.Copy.X86_64.memoryImage, show j < Discv5.Copy.Image.x86_64.length from fits]
  dsimp only at same
  rw [actual] at same
  have bytes : copyChunks.flatMap Array.toList = Discv5.Copy.Image.x86_64 := rfl
  change UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 j)) = (copyChunks.flatMap Array.toList)[j]!
  rw [bytes]
  have known : j < Discv5.Copy.Image.x86_64.length := fits
  rw [List.getElem?_eq_getElem known] at same
  rw [getElem!_pos Discv5.Copy.Image.x86_64 j known]
  exact Option.some.inj same

theorem copyFetched {s : Cpu} {base : Val} {i : Instr} (loadedCode : loaded copyChunks base s)
    (fetched : Discv5.Copy.X86_64.fetch base s = some i)
    (image : Discv5.Copy.X86_64.ImageLoaded base s.mem) :
    Crypto.X86_64.FieldReplay.fetch ((copyFamily base).decoder ()) copyChunks base s = some i := by
  let off := (s.rip - base).toNat
  change (if off ∈ Discv5.Copy.X86_64.offsets then
    Discv5.Copy.X86_64.decode ((Discv5.Copy.X86_64.memoryImage base s.mem).drop off) else none) = some i at fetched
  have inList : off ∈ Discv5.Copy.X86_64.offsets := by
    by_contra h
    rw [if_neg h] at fetched
    contradiction
  have pc := Crypto.ARM64.Imported.address_reconstruct base s.rip
  have parses : ∀ n : Fin 9, n.val ∈ Discv5.Copy.X86_64.offsets →
      decodeAt (fun a => Discv5.Copy.X86_64.decode a.toList) copyChunks n.val =
        Discv5.Copy.X86_64.decode (Discv5.Copy.Image.x86_64.drop n.val) := by decide +kernel
  have fits : off < 9 := by
    simp [Discv5.Copy.X86_64.offsets] at inList
    omega
  apply fetch_loaded loadedCode pc.symm (by omega)
  change decodeAt (fun a => Discv5.Copy.X86_64.decode a.toList) copyChunks off = _
  rw [parses ⟨off, fits⟩ inList]
  unfold Discv5.Copy.X86_64.ImageLoaded at image
  rwa [if_pos inList, image] at fetched


def copyObservationData (observed : Discv5.Copy.X86_64.Observation) : List DataAccess :=
  (observed.read.toList.map fun (p, n) => ⟨false, p, n⟩) ++
    (observed.write.toList.map fun p => ⟨true, p, 1⟩)

private theorem copy_form {i : Instr} (member : i ∈ Discv5.Copy.X86_64.instructions) :
    (copyFamily 0).form () i := by
  simp only [Discv5.Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact Or.inl (.scalar ⟨.mov .q (.reg .rcx) (.reg .rdx), rfl⟩)
  · exact Or.inr rfl
  · exact Or.inl (.scalar ⟨.mov .q (.reg .rax) (.reg .rdi), rfl⟩)
  · exact Or.inl (.scalar ⟨.ret, rfl⟩)

private theorem copy_seen (s : Cpu) {i : Instr} (member : i ∈ Discv5.Copy.X86_64.instructions) :
    copyObserve s i = some (copyObservationData (Discv5.Copy.X86_64.observe s i)) := by
  simp only [Discv5.Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · rfl
  · unfold copyObserve
    rw [if_pos rfl]
    by_cases zero : s.regs.rcx = 0#64
    · simp [copyData, Discv5.Copy.X86_64.observe, Discv5.Copy.X86_64.copyBytes, zero, copyObservationData]
    · simp [copyData, Discv5.Copy.X86_64.observe, Discv5.Copy.X86_64.copyBytes, zero, copyObservationData]
  · rfl
  · rfl

private theorem copy_shape (s : Cpu) {i : Instr} (member : i ∈ Discv5.Copy.X86_64.instructions) :
    (Discv5.Copy.X86_64.observe s i).fetch = s.rip ∧
    (Discv5.Copy.X86_64.observe s i).width = i.len := by
  simp only [Discv5.Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  · by_cases zero : s.regs.rcx = 0#64 <;>
      simp [Discv5.Copy.X86_64.observe, Discv5.Copy.X86_64.copyBytes, zero]
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

def copyGrants (authority : Authority) : Discv5.Copy.X86_64.Grants :=
  ⟨authority.executable, authority.readable, authority.writable⟩

structure CopyCanonical (start : Cpu) : Prop where
  code : ∀ p, (Discv5.Copy.X86_64.code start).Contains p → canonical p = true
  source : ∀ p, (Discv5.Copy.X86_64.source start).Contains p → canonical p = true
  dest : ∀ p, (Discv5.Copy.X86_64.destination start).Contains p → canonical p = true
  stack : ∀ p, (Discv5.Copy.X86_64.stack start).Contains p → canonical p = true

private theorem copy_rights {authority : Authority} {start s : Cpu} {i : Instr}
    (canonicalBytes : CopyCanonical start) (member : i ∈ Discv5.Copy.X86_64.instructions)
    (grant : Discv5.Copy.X86_64.Granted (copyGrants authority) start
      (Discv5.Copy.X86_64.observe s i)) :
    PermittedAccesses authority s i (copyObservationData (Discv5.Copy.X86_64.observe s i)) := by
  let obs := Discv5.Copy.X86_64.observe s i
  have shape := copy_shape s member
  constructor
  · intro p hit
    obtain ⟨j, inside, rfl⟩ := hit
    have exec := grant.1 j (shape.2.symm ▸ inside)
    rw [shape.1] at exec
    exact ⟨canonicalBytes.code _ exec.1, exec.2⟩
  · intro access present p hit
    change access ∈ copyObservationData obs at present
    rw [copyObservationData, List.mem_append] at present
    rcases present with read | write
    · obtain ⟨⟨addr, n⟩, appears, rfl⟩ := List.mem_map.mp read
      have readAddress : obs.read = some (addr, n) := Option.mem_toList.mp appears
      obtain ⟨j, inside, rfl⟩ := hit
      obtain ⟨scope, readable⟩ := grant.2.1 addr n readAddress j inside
      exact ⟨scope.elim (canonicalBytes.source _) (canonicalBytes.stack _), readable⟩
    · obtain ⟨addr, appears, rfl⟩ := List.mem_map.mp write
      have writes : obs.write = some addr := Option.mem_toList.mp appears
      obtain ⟨j, inside, rfl⟩ := hit
      have jzero : j = 0 := by change j < 1 at inside; omega
      subst j
      simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
        And.intro (canonicalBytes.dest addr (grant.2.2 addr writes).1) (grant.2.2 addr writes).2

theorem copyLoaded_image {s : Cpu} {base : Val}
    (physical : Crypto.X86_64.FieldReplay.loaded copyChunks base s) :
    Discv5.Copy.X86_64.ImageLoaded base s.mem := by
  unfold Discv5.Copy.X86_64.ImageLoaded Discv5.Copy.X86_64.memoryImage
  apply List.ext_getElem
  · simp
  · intro j bound _
    have eq := physical j (show j < byteLength copyChunks from by simpa using bound)
    have loadedByte : UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 j)) =
        Discv5.Copy.Image.x86_64[j]! := eq
    have jfits : j < Discv5.Copy.Image.x86_64.length := by simpa using bound
    rw [getElem!_pos _ j jfits] at loadedByte
    simpa [List.getElem_range] using loadedByte

theorem copy_replay {authority : Authority} {start s t : Cpu} {trace : List Discv5.Copy.X86_64.Observation}
    (run : Discv5.Copy.X86_64.Retires start.rip (Discv5.Copy.X86_64.continuation start) s trace t)
    (physical : Crypto.X86_64.FieldReplay.loaded copyChunks start.rip s)
    (imageRights : CodeAuthority copyChunks start.rip authority)
    (canonicalBytes : CopyCanonical start)
    (granted : ∀ obs ∈ trace, Discv5.Copy.X86_64.Granted (copyGrants authority) start obs) :
    ∃ events, LinkedReplay (copyFamily start.rip) authority s events t ∧
      events.map (fun event => (event.1, event.2.1.len, event.2.2)) =
        trace.map (fun obs => (obs.fetch, obs.width, copyObservationData obs)) := by
  induction run with
  | done => exact ⟨[], .nil _, rfl⟩
  | @next initial result instruction remaining live _ fetched tail ih =>
    have image := copyLoaded_image physical
    have parsed := copyFetched physical fetched image
    have known : instruction ∈ Discv5.Copy.X86_64.instructions := by
      dsimp only [Discv5.Copy.X86_64.fetch] at fetched
      split at fetched
      · exact Discv5.Copy.X86_64.decode_member fetched
      · contradiction
    have rights := copy_rights canonicalBytes known (granted _ List.mem_cons_self)
    have one : LinkedReplay (copyFamily start.rip) authority initial
        [(initial.rip, instruction, copyObservationData (Discv5.Copy.X86_64.observe initial instruction))]
        (step instruction initial) :=
      .step (r := ()) live parsed (copy_form known) (copy_seen initial known) rights (.nil _)
    obtain ⟨events, replay, receipts⟩ := ih (one.keeps_code imageRights physical)
      (fun obs present => granted obs (List.mem_cons_of_mem _ present))
    refine ⟨_, one.append replay, ?_⟩
    have shape := copy_shape initial known
    simp only [List.cons_append, List.nil_append, List.map_cons, ← shape.1, ← shape.2, receipts]


theorem checked_copy {authority : Authority} {start : Cpu}
    (entry : Discv5.Copy.X86_64.Entry (copyGrants authority) start)
    (canonicalBytes : CopyCanonical start)
    (imageRights : CodeAuthority copyChunks start.rip authority) :
    ∃ final native observations, LinkedReplay (copyFamily start.rip) authority start native final ∧
      Discv5.Copy.X86_64.Completed start final observations ∧ final.ms = none ∧
      native.map (fun e => (e.1, e.2.1.len, e.2.2)) =
        observations.map (fun obs => (obs.fetch, obs.width, copyObservationData obs)) ∧
      Discv5.Copy.X86_64.readBytes final.mem start.regs.rdi start.regs.rdx.toNat =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes start.mem start.regs.rsi start.regs.rdx.toNat) ∧
      final.regs.rax = start.regs.rdi + start.regs.rdx ∧
      Discv5.Copy.X86_64.kept final = Discv5.Copy.X86_64.kept start ∧
      final.regs.rsp = start.regs.rsp + 8 ∧
      (∀ p, ¬(Discv5.Copy.X86_64.destination start).Contains p → final.mem.read p = start.mem.read p) := by
  let registered := _root_.X86_64.discv5_copy.equal
  obtain ⟨⟨final, observations, completed, live, _⟩, _⟩ :=
    registered.termination (copyGrants authority) start entry
  obtain ⟨granted, frame⟩ := registered.memorySafety _ _ _ _ entry completed
  obtain ⟨bytes, returned⟩ := registered.reference _ _ _ _ entry completed
  obtain ⟨kept, sp, _⟩ := registered.abi _ _ _ _ entry completed
  obtain ⟨native, replay, observationsMatch⟩ :=
    copy_replay completed.1 (copyLoaded entry.loaded) imageRights canonicalBytes granted
  exact ⟨final, native, observations, replay, completed, live, observationsMatch, bytes, returned, kept, sp, frame⟩

abbrev Routine := Sum (Sum Unit Crypto.AES128GCMAD.X86_64.Image) Unit

def fullFamily (base copyBase gcmBase : Val) (copy gcm : UInt32) : Family Routine where
  bytes := Sum.elim (family base gcmBase copy gcm).bytes (copyFamily copyBase).bytes
  address := Sum.elim (family base gcmBase copy gcm).address (copyFamily copyBase).address
  decoder := Sum.elim (family base gcmBase copy gcm).decoder (copyFamily copyBase).decoder
  form := Sum.elim (family base gcmBase copy gcm).form (copyFamily copyBase).form
  observes := Sum.elim (family base gcmBase copy gcm).observes (copyFamily copyBase).observes
  observes_overlay chosen := by
    cases chosen
    · exact (family base gcmBase copy gcm).observes_overlay _
    · exact (copyFamily copyBase).observes_overlay _
  memory_effect {r} := by
    cases r
    · exact (family base gcmBase copy gcm).memory_effect
    · exact (copyFamily copyBase).memory_effect
  platform {r} := by
    cases r
    · exact (family base gcmBase copy gcm).platform
    · exact (copyFamily copyBase).platform

theorem lift_wrapper_and_open {base copyBase gcmBase : Val} {copy gcm : UInt32} {authority : Authority}
    {s t : Cpu} {events : List Event}
    (run : LinkedReplay (family base gcmBase copy gcm) authority s events t) :
    LinkedReplay (fullFamily base copyBase gcmBase copy gcm) authority s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t r i events data live fetched form observed grants _ ih =>
    exact @LinkedReplay.step Routine (fullFamily base copyBase gcmBase copy gcm) authority
      s t (.inl r) i events data live fetched form observed grants ih

theorem lift_copy {base copyBase gcmBase : Val} {copy gcm : UInt32} {authority : Authority}
    {s t : Cpu} {events : List Event}
    (run : LinkedReplay (copyFamily copyBase) authority s events t) :
    LinkedReplay (fullFamily base copyBase gcmBase copy gcm) authority s events t := by
  induction run with
  | nil => exact .nil _
  | @step s t r i events data live fetched form observed grants _ ih =>
    exact @LinkedReplay.step Routine (fullFamily base copyBase gcmBase copy gcm) authority
      s t (.inr r) i events data live fetched form observed grants ih

end Discv5.MessageDecrypt.X86_64
