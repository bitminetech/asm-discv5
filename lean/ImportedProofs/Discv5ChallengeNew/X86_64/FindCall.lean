import ImportedProofs.Discv5ChallengeNew.X86_64.CopyCall
import Equal.Discv5NodeFindX86_64
import Proofs.Discv5NodeFindReference

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)

def findAuthority (a : Authority) : NodeFind.X86_64.Authority :=
  {read := a.readable, exec := a.executable, write := a.writable}

def findCode (s : Cpu) : Region := ⟨nodeFindBase s.rip, NodeFind.Image.x86_64.length⟩
def compareCode (s : Cpu) : Region :=
  ⟨NodeFind.X86_64.target (nodeFindBase s.rip), Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩
def findStack (s : Cpu) : Region := ⟨s.regs.rsp - 128#64, 64⟩

structure FindCall (s u : Cpu) : Prop where
  frame : Frame s u.mem
  pc : u.rip = nodeFindBase s.rip
  sp : u.regs.rsp = (callSlot s).base
  live : u.ms = none
  forward : u.flags.df = false
  contextArg : u.regs.rdi = scratch s
  senderArg : u.regs.rsi = senderAddress s
  link : NodeFind.X86_64.continuation u = s.rip + 183#64

theorem FindCall.stack {s u : Cpu} (call : FindCall s u) :
    NodeFind.X86_64.stack u = ⟨(findStack s).base, (findStack s).bytes⟩ := by
  simp only [NodeFind.X86_64.stack, call.sp, callSlot, findStack]
  congr 1
  bv_omega

theorem FindCall.context {s u : Cpu} (call : FindCall s u) :
    NodeFind.X86_64.context u = rootAddress s := by
  simp only [NodeFind.X86_64.context, call.contextArg, rootAddress]

theorem FindCall.root {s u : Cpu} {sha d a} (entry : Entry s sha d a) (call : FindCall s u) :
    u.mem.readSize .q (NodeFind.X86_64.context u) = root s := by
  rw [call.context]
  exact call.frame.rootWord entry

theorem FindCall.table {s u : Cpu} {sha d a} (entry : Entry s sha d a) (call : FindCall s u) :
    NodeFind.X86_64.table u = tableAddress s := by
  simp only [NodeFind.X86_64.table, call.root entry, tableAddress]
  rfl

theorem find_stack_location {s : Cpu} {sha d a} (entry : Entry s sha d a) :
    (findStack s).base.toNat + 64 = (callSlot s).base.toNat ∧
    (stackBytes s).base.toNat ≤ (findStack s).base.toNat ∧
    (callSlot s).base.toNat + 8 ≤ (stackBytes s).base.toNat + 728 := by
  have floor := entry.frameAvailable
  change (s.regs.rsp - 128#64).toNat + 64 = (s.regs.rsp - 64#64).toNat ∧
    (s.regs.rsp - 728#64).toNat ≤ (s.regs.rsp - 128#64).toNat ∧
    (s.regs.rsp - 64#64).toNat + 8 ≤ (s.regs.rsp - 728#64).toNat + 728
  rw [BitVec.toNat_sub_of_le (show (128#64).toNat ≤ s.regs.rsp.toNat by change 128 ≤ _; omega),
    BitVec.toNat_sub_of_le (show (64#64).toNat ≤ s.regs.rsp.toNat by change 64 ≤ _; omega),
    BitVec.toNat_sub_of_le (show (728#64).toNat ≤ s.regs.rsp.toNat from floor)]
  simp only [show (128#64).toNat = 128 by rfl, show (64#64).toNat = 64 by rfl,
    show (728#64).toNat = 728 by rfl]
  omega

theorem find_stack_within {s : Cpu} {sha d a} (entry : Entry s sha d a)
    {p : Val} (inside : (findStack s).Contains p) : (stackBytes s).Contains p := by
  have geom := find_stack_location entry
  change (findStack s).base.toNat ≤ p.toNat ∧ p.toNat < (findStack s).base.toNat + 64 at inside
  change (stackBytes s).base.toNat ≤ p.toNat ∧ p.toNat < (stackBytes s).base.toNat + 728
  omega

theorem find_stack_separate {s : Cpu} {sha d a} (entry : Entry s sha d a) :
    (findStack s).Disjoint (callSlot s) := by
  intro p hit
  have geom := (find_stack_location entry).1
  obtain ⟨within, onReturn⟩ := hit
  have low : p.toNat < (findStack s).base.toNat + 64 := within.2
  exact (Nat.not_le.mpr (geom ▸ low)) onReturn.1

theorem Frame.findLoaded {s : Cpu} {m : Mem} {sha d a}
    (entry : Entry s sha d a) (frame : Frame s m) :
    NodeFind.X86_64.ImageLoaded (nodeFindBase s.rip) m := by
  unfold NodeFind.X86_64.ImageLoaded
  apply Eq.trans _ entry.nodeFind
  unfold NodeFind.X86_64.memoryImage
  apply List.map_congr_left
  intro i hit
  have member : findCode s ∈ codeRegions s sha := by simp [findCode, codeRegions]
  have resident := caller_region_contains_offset _ (entry.codeValid _ member) i (List.mem_range.mp hit)
  exact congrArg UInt8.ofBitVec (frame.shared entry (shared_code member resident))

theorem Frame.compareLoaded {s : Cpu} {m : Mem} {sha d a}
    (entry : Entry s sha d a) (frame : Frame s m) :
    Discv5.Model.ByteEqual.X86_64.ImageLoaded (NodeFind.X86_64.target (nodeFindBase s.rip)) m := by
  intro site
  apply Eq.trans _ (entry.compare site)
  unfold Discv5.Model.ByteEqual.X86_64.codeBytes
  apply List.map_congr_left
  intro i hit
  have member : compareCode s ∈ codeRegions s sha := by simp [compareCode, codeRegions]
  have width := List.mem_range.mp hit
  have fit : ∀ j : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[j.val]! +
      Discv5.Model.ByteEqual.X86_64.instructions[j.val]!.len ≤
      Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
  have bound := fit site
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply congrArg UInt8.ofBitVec
  exact frame.shared entry (shared_code member (caller_region_contains_offset _
    (entry.codeValid _ member) _ (by change _ < Discv5.Model.ByteEqual.Image.x86_64Bytes.length; omega)))

theorem find_entry {s u : Cpu} {sha d a} (entry : Entry s sha d a) (call : FindCall s u) :
    NodeFind.X86_64.Entry (findAuthority a) u := by
  have nodeMember : findCode s ∈ codeRegions s sha := by simp [findCode, codeRegions]
  have byteMember : compareCode s ∈ codeRegions s sha := by simp [compareCode, codeRegions]
  have needleMember : senderBytes s ∈ dataRegions s := by simp [dataRegions]
  have wrapperMember : wrapperCode s ∈ codeRegions s sha := by simp [wrapperCode, codeRegions]
  have returned := child_call_continuation entry (by decide : 183 < extent)
  have atResume := caller_region_contains_offset (wrapperCode s) (entry.codeValid _ wrapperMember)
    183 (by decide : 183 < extent)
  have codePair := entry.codeSeparate
  unfold codeRegions at codePair
  have findCompare : (findCode s).Disjoint (compareCode s) :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp codePair).2).2).2).1 _ (by simp [compareCode])
  have stackNat : u.regs.rsp.toNat = s.regs.rsp.toNat - 64 := by
    rw [call.sp]
    change (s.regs.rsp - 64#64).toNat = _
    exact BitVec.toNat_sub_of_le (show (64#64).toNat ≤ s.regs.rsp.toNat from by
      have := entry.frameAvailable
      change 64 ≤ _
      omega)
  have onStack {p : Val} (within : (NodeFind.X86_64.stack u).Contains p) :
      (stackBytes s).Contains p := by
    rw [call.stack] at within
    exact find_stack_within entry within
  have caller {p : Val} (within : (NodeFind.X86_64.callerCode u).Contains p) :
      (findCode s).Contains p := by
    simpa only [NodeFind.X86_64.callerCode, call.pc] using within
  have callee {p : Val} (within : (NodeFind.X86_64.calleeCode u).Contains p) :
      (compareCode s).Contains p := by
    simpa only [NodeFind.X86_64.calleeCode, call.pc] using within
  have rootLoan {p : Val} (within : (NodeFind.X86_64.contextLoan u).Contains p) :
      (rootBytes s).Contains p := by
    simpa only [NodeFind.X86_64.contextLoan, call.context] using within
  have senderLoan {p : Val} (within : (NodeFind.X86_64.needleLoan u).Contains p) :
      (senderBytes s).Contains p := by
    simpa only [NodeFind.X86_64.needleLoan, NodeFind.X86_64.needle, call.senderArg] using within
  have nodesLoan {p : Val} (within : (NodeFind.X86_64.tableLoan u).Contains p) :
      (tableLoan s).Contains p := by
    simpa only [NodeFind.X86_64.tableLoan, call.table entry] using within
  have returnLoan {p : Val} (within : (NodeFind.X86_64.returnSlot u).Contains p) :
      (callSlot s).Contains p := by
    simpa only [NodeFind.X86_64.returnSlot, call.sp] using within
  refine ⟨call.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, call.forward, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [call.pc]
    exact call.frame.findLoaded entry
  · rw [call.pc]
    exact call.frame.compareLoaded entry
  · rw [NodeFind.X86_64.callerCode, call.pc]
    exact entry.codeValid _ nodeMember
  · rw [NodeFind.X86_64.calleeCode, call.pc]
    exact entry.codeValid _ byteMember
  · rw [call.pc]
    unfold nodeFindBase
    have base := entry.coreBase
    rw [BitVec.toNat_sub_of_le (show (0x780#64).toNat ≤ s.rip.toNat by change 0x780 ≤ _; omega)]
    change 7696 ≤ s.rip.toNat - 0x780
    omega
  · exact fun p left right => findCompare p ⟨caller right, callee left⟩
  · have := entry.frameAvailable
    omega
  · have := entry.stackAligned
    have := entry.frameAvailable
    omega
  · rw [NodeFind.X86_64.returnSlot, call.sp]
    exact call_slot_valid entry
  · rw [call.contextArg]
    have := entry.scratchExtent
    omega
  · rw [NodeFind.X86_64.needleLoan, NodeFind.X86_64.needle, call.senderArg]
    exact entry.dataValid _ needleMember
  · rw [call.root entry]
    exact entry.stateExtent
  · exact fun p inside => ⟨entry.executable p ⟨findCode s, nodeMember, caller inside⟩,
      entry.canonicalBytes p (.inl (shared_code nodeMember (caller inside)))⟩
  · exact fun p inside => ⟨entry.executable p ⟨compareCode s, byteMember, callee inside⟩,
      entry.canonicalBytes p (.inl (shared_code byteMember (callee inside)))⟩
  · exact fun p inside => ⟨entry.readable p ⟨rootBytes s, by simp [dataRegions], rootLoan inside⟩,
      entry.canonicalBytes p (.inl (shared_data (r := rootBytes s) (by simp [dataRegions]) (rootLoan inside)))⟩
  · exact fun p inside => ⟨entry.readable p ⟨senderBytes s, by simp [needleMember], senderLoan inside⟩,
      entry.canonicalBytes p (.inl (shared_data needleMember (senderLoan inside)))⟩
  · exact fun p inside => ⟨entry.readable p ⟨tableLoan s, by simp [dataRegions], nodesLoan inside⟩,
      entry.canonicalBytes p (.inl (shared_data (r := tableLoan s) (by simp [dataRegions]) (nodesLoan inside)))⟩
  · intro p inside
    have place := onStack inside
    exact ⟨entry.readable p ⟨stackBytes s, by simp, place⟩,
      entry.canonicalBytes p (.inr ⟨stackBytes s, by simp, place⟩)⟩
  · exact fun p inside => entry.writable p ⟨stackBytes s, by simp, onStack inside⟩
  · intro p inside
    have place := call_slot_within entry (returnLoan inside)
    exact ⟨entry.readable p ⟨stackBytes s, by simp, place⟩,
      entry.canonicalBytes p (.inr ⟨stackBytes s, by simp, place⟩)⟩
  · intro p inside
    have separate := entry.separated p ⟨stackBytes s, by simp, onStack inside⟩
    refine ⟨fun code => separate (shared_code nodeMember (caller code)),
      fun code => separate (shared_code byteMember (callee code)), ?_, ?_, ?_, ?_⟩
    · exact fun root => separate (shared_data (r := rootBytes s) (by simp [dataRegions]) (rootLoan root))
    · exact fun sender => separate (shared_data needleMember (senderLoan sender))
    · exact fun table => separate (shared_data (r := tableLoan s) (by simp [dataRegions]) (nodesLoan table))
    · intro ret
      rw [call.stack] at inside
      exact find_stack_separate entry p ⟨inside, returnLoan ret⟩
  · rw [call.link]
    exact entry.canonicalBytes _ (.inl returned.1)
  · rw [call.link]
    exact returned.2
  · rw [call.link]
    have separate := (List.pairwise_cons.mp entry.codeSeparate).1
    exact ⟨fun hit => separate (findCode s) (by simp [findCode]) _ ⟨atResume, caller hit⟩,
      fun hit => separate (compareCode s) (by simp [compareCode]) _ ⟨atResume, callee hit⟩⟩

def matchedSlot (s : Cpu) : Option Nat :=
  NodeFind.reference (input s).nodes
    (fun n => if h : n < 32 then (input s).sender ⟨n, h⟩ else 0#8)

theorem matched_sequence (s : Cpu) :
    knownSequence (input s) = ((matchedSlot s).map (input s).sequence).getD 0#64 := rfl

theorem FindCall.request_same {s v : Cpu} {sha d authority} (entry : Entry s sha d authority)
    (call : FindCall s v) (j : Nat) (bound : j < NodeFind.identifierSize) :
    NodeFind.X86_64.request v j = (if h : j < 32 then (input s).sender ⟨j, h⟩ else 0#8) := by
  change j < 32 at bound
  rw [dif_pos bound]
  unfold NodeFind.X86_64.request NodeFind.X86_64.needle
  rw [call.senderArg]
  exact call.frame.readData entry (r := senderBytes s) (by simp [dataRegions]) bound

theorem table_reads {s : Cpu} {m : Mem} {sha d authority} (entry : Entry s sha d authority)
    (frame : Frame s m) {i off : Nat} (index : i < NodeFind.slotCount) (within : off < NodeFind.slotSize) :
    m.read (nodeAddress s i + BitVec.ofNat 64 off) =
      s.mem.read (nodeAddress s i + BitVec.ofNat 64 off) := by
  unfold nodeAddress NodeFind.X86_64.slotAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply frame.readData entry (r := tableLoan s) (by simp [dataRegions])
  change i * 448 + off < 442 * 448
  change i < 442 at index
  change off < 448 at within
  omega

theorem FindCall.marker_same {s v : Cpu} {sha d authority} (entry : Entry s sha d authority)
    (call : FindCall s v) (i : Nat) (bound : i < NodeFind.slotCount) :
    (NodeFind.X86_64.slotData v i).marker = ((input s).nodes i).marker := by
  unfold NodeFind.X86_64.slotData
  rw [call.table entry]
  exact table_reads entry call.frame bound (off := 104) (by decide)

theorem FindCall.identifier_same {s v : Cpu} {sha d authority} (entry : Entry s sha d authority)
    (call : FindCall s v) (i j : Nat) (bound : i < NodeFind.slotCount) (read : j < NodeFind.identifierSize) :
    (NodeFind.X86_64.slotData v i).identifier j = ((input s).nodes i).identifier j := by
  unfold NodeFind.X86_64.slotData
  rw [call.table entry]
  change v.mem.read (nodeAddress s i + 0#64 + BitVec.ofNat 64 j) =
    s.mem.read (nodeAddress s i + BitVec.ofNat 64 j)
  rw [BitVec.add_zero]
  exact table_reads entry call.frame bound (by change j < 448; change j < 32 at read; omega)

theorem FindCall.match_same {s v : Cpu} {sha d authority} (entry : Entry s sha d authority)
    (call : FindCall s v) :
    NodeFind.reference (NodeFind.X86_64.slotData v) (NodeFind.X86_64.request v) = matchedSlot s := by
  apply Option.eq_of_eq_some
  intro i
  unfold matchedSlot
  rw [NodeFind.reference_is_first, NodeFind.reference_is_first]
  constructor <;> rintro ⟨hi, used, equal, first⟩ <;>
    refine ⟨hi, ?_, ?_, ?_⟩
  · rwa [← call.marker_same entry i hi]
  · intro j hj
    rw [← call.identifier_same entry i j hi hj, ← call.request_same entry j hj]
    exact equal j hj
  · intro j hj
    have inRange : j < NodeFind.slotCount := by omega
    rcases first j hj with free | ⟨k, hk, diff⟩
    · exact .inl ((call.marker_same entry j inRange).symm.trans free)
    · refine .inr ⟨k, hk, ?_⟩
      rwa [← call.identifier_same entry j k inRange hk, ← call.request_same entry k hk]
  · rwa [call.marker_same entry i hi]
  · intro j hj
    rw [call.identifier_same entry i j hi hj, call.request_same entry j hj]
    exact equal j hj
  · intro j hj
    have inRange : j < NodeFind.slotCount := by omega
    rcases first j hj with free | ⟨k, hk, diff⟩
    · exact .inl ((call.marker_same entry j inRange).trans free)
    · refine .inr ⟨k, hk, ?_⟩
      rwa [call.identifier_same entry j k inRange hk, call.request_same entry k hk]

theorem FindCall.result_same {s v : Cpu} {sha d authority} (entry : Entry s sha d authority)
    (call : FindCall s v) : NodeFind.X86_64.resultAddress v =
      ((matchedSlot s).map (nodeAddress s)).getD 0#64 := by
  unfold NodeFind.X86_64.resultAddress
  rw [call.table entry, call.match_same entry]
  rfl

theorem find_result {s u t : Cpu} {sha d authority} {trace}
    (entry : Entry s sha d authority) (call : FindCall s u)
    (actual : NodeFind.X86_64.Completed u t trace) :
    Frame s t.mem ∧ t.regs.rax = ((matchedSlot s).map (nodeAddress s)).getD 0#64 := by
  have valid := find_entry entry call
  let proof := _root_.X86_64.discv5_node_find.equal
  have frame := (proof.memorySafety _ _ _ _ valid actual).2
  refine ⟨?_, (proof.reference _ _ _ _ valid actual).trans (call.result_same entry)⟩
  intro p outside
  apply (frame p ?_).trans (call.frame p outside)
  rw [call.stack]
  exact fun inside => outside ⟨stackBytes s, by simp, find_stack_within entry inside⟩

def findAccess (o : NodeFind.X86_64.Access) : AccessEvent where
  reads p := (∃ i < o.length, p = o.pc + BitVec.ofNat 64 i) ∨
    ∃ base n, o.read = some (base, n) ∧ ∃ i < n, p = base + BitVec.ofNat 64 i
  writes p := ∃ base n, o.write = some (base, n) ∧ ∃ i < n, p = base + BitVec.ofNat 64 i
  releases _ := False
  changesProtection _ := False

theorem find_access {s u t : Cpu} {sha d authority} {trace}
    (entry : Entry s sha d authority) (call : FindCall s u)
    (actual : NodeFind.X86_64.Completed u t trace)
    (o : NodeFind.X86_64.Access) (seen : o ∈ trace) :
    CallAccess (scope s sha) (findAccess o) := by
  have admitted := find_entry entry call
  have grant := (_root_.X86_64.discv5_node_find.equal.memorySafety _ _ _ _ admitted actual).1 o seen
  have ownMember : findCode s ∈ codeRegions s sha := by simp [findCode, codeRegions]
  have childMember : compareCode s ∈ codeRegions s sha := by simp [compareCode, codeRegions]
  have fromStack {p : Val} (inside : (NodeFind.X86_64.stack u).Contains p) :
      (scope s sha).exclusive p := by
    rw [call.stack] at inside
    exact ⟨stackBytes s, by simp, find_stack_within entry inside⟩
  refine ⟨?_, ?_, fun _ bad => bad.elim, fun _ bad => bad.elim⟩
  · rintro p (⟨i, bound, rfl⟩ | ⟨base, len, event, i, bound, rfl⟩)
    · rcases (grant.1 i bound).1 with own | child
      · rw [NodeFind.X86_64.callerCode, call.pc] at own
        exact .inl (shared_code ownMember own)
      · rw [NodeFind.X86_64.calleeCode, call.pc] at child
        exact .inl (shared_code childMember child)
    · rcases (grant.2.1 base len event i bound).1 with context | identifier | table | stack | ret
      · rw [NodeFind.X86_64.contextLoan, call.context] at context
        exact .inl (shared_data (r := rootBytes s) (by simp [dataRegions]) context)
      · rw [NodeFind.X86_64.needleLoan, NodeFind.X86_64.needle, call.senderArg] at identifier
        exact .inl (shared_data (r := senderBytes s) (by simp [dataRegions]) identifier)
      · rw [NodeFind.X86_64.tableLoan, call.table entry] at table
        exact .inl (shared_data (r := tableLoan s) (by simp [dataRegions]) table)
      · exact .inr (fromStack stack)
      · rw [NodeFind.X86_64.returnSlot, call.sp] at ret
        exact .inr ⟨stackBytes s, by simp, call_slot_within entry ret⟩
  · rintro p ⟨base, len, event, i, bound, rfl⟩
    exact fromStack (grant.2.2 base len event i bound).1

end Discv5.ChallengeNew.X86_64
