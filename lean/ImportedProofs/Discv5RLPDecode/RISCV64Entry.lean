import ImportedProofs.Discv5RLPDecode.RISCV64Expected
import RlpProofs.RISCV64.DecodeCheckedTrace
import RlpProofs.RISCV64.DecodeControl
import RlpProofs.RISCV64.NestedGrants

namespace Discv5.RLPDecode.RISCV64User

open Crypto.Baseline (Authority Region)
open Crypto.RISCV64 (Addr CPU Access Width)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Rlp.Baseline (Placement Event)
open Rlp.Layout Rlp.Reference Rlp.RISCV64

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def wireAddress (i : Invocation) : Addr :=
  i.encoded.base + BitVec.ofNat 64 i.offset

theorem Input.wire {i : Invocation} {p a s} (ready : Input i p a s)
    (j : Nat) (inside : j < i.bytes.size) :
    i.call.inputReadable ((wireAddress i) + BitVec.ofNat 64 j) ∧
    p.footprint i.call ((wireAddress i) + BitVec.ofNat 64 j) := by
  have valid := ready.encoded.1.1.1
  have fits := ready.encoded.1.2.2.2.1
  obtain ⟨payload, within⟩ := subregion valid fits (by omega : 0 < 1 * i.bytes.size)
  have member := caller_region_contains_offset _ payload j (by omega : j < 1 * i.bytes.size)
  exact ⟨Or.inr member, ⟨i.encoded, by simp [Invocation.call, Call.inputs],
    within _ member⟩⟩

theorem Input.arena {i : Invocation} {p a s} (ready : Input i p a s) :
    Rlp.ARM64.DecodeArena (p.footprint i.call) s.mem (wireAddress i) i.bytes i.items := by
  have loan (x : Addr) (inside : i.items.Contains x) :
      ∃ r ∈ i.call.mutableRegions, r.Contains x :=
    ⟨i.items, by simp [Invocation.call, Call.mutableRegions], inside⟩
  have grant (x : Addr) (inside : i.items.Contains x) :=
    ready.place.2.2.2.2.2.2.2.2 x (Or.inr (loan x inside))
  refine ⟨ready.sized, ?_, ?_, fun j inside => (ready.wire j inside).2, ?_,
    fun x inside => ready.loans.readableBytes _ (.inr (.inr (.inr (loan x inside)))) (grant x inside).1,
    fun x inside => ready.loans.writableBytes _ (Or.inr (loan x inside)) (grant x inside).2,
    fun x inside => ⟨i.items, by simp [Invocation.call, Call.mutableRegions, Call.inputs], inside⟩⟩
  · intro j
    simp only [wireAddress, Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ready.encoded.2 j
  · intro j inside
    have readable := (ready.wire j inside).1
    exact ready.loans.readableBytes _ (.inl readable) (ready.place.2.2.2.2.2.2.2.1 _ (.inl readable))
  · intro j inside overlap
    have gap := ready.place.2.2.2.2.2.1.2 i.items (by simp [Invocation.call, Call.mutableRegions])
      i.encoded (by simp [Invocation.call, Call.inputs])
    apply gap _ ⟨overlap, ?_⟩
    rw [wireAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ ready.encoded.1.1.1 _ (by have := ready.encoded.1.2.2.2.1; omega)

theorem Input.body {i : Invocation} {p a s} (ready : Input i p a s) :
    ∃ beforeReturn exit,
      ControlPath .decode p.code.base s (decodeBodyRows s i.bytes i.items) beforeReturn ∧
      beforeReturn.pc = decodeAt p.code.base exit.offset ∧
      beforeReturn.mem = Rlp.ARM64.applyDecodeWrites i.items.base s.mem (decodeBodyWrites i.bytes i.items) ∧
      DecodeNativeResult i.items (rlp_decode i.bytes i.items.bytes) beforeReturn exit ∧
      blockObservations (decodeBodyRows s i.bytes i.items) =
        decodeBodyTrace p.code.base i.encoded i.items i.offset i.bytes := by
  have positive := i.admitted.1
  have count := ready.encoded.1.2.2.2.2.2
  have offset := ready.encoded.1.2.2.2.2.1
  have pc : s.pc = decodeAt p.code.base 0 := by simpa [decodeAt] using ready.entryPC
  let world : DecodeWorld := ⟨p.code.base, (wireAddress i), i.bytes, i.items, p.footprint i.call, count.1⟩
  obtain ⟨first, writes, cursor, mode⟩ :=
    decode_prepare (w := world) pc (ready.inputRegister.symm ▸ offset)
      (ready.inputRegister.symm ▸ count) positive
      (congrArg (· + BitVec.ofNat 64 i.offset) ready.inputRegister) ready.tableRegister ready.arena
  let middle := applySites s (decodePrepareRows i.items.bytes)
  have scanner := decode_scan world middle 0 i.bytes.size (Nat.le_refl _) (Nat.zero_le _)
    [] #[] #[] true cursor mode
  obtain ⟨exit, atExit, value⟩ := scanner.exit
  have nonempty : i.bytes.size ≠ 0 := by omega
  refine ⟨decodeWalk middle (decodeBodyParts i.bytes i.items), exit, ?_, atExit, ?_, ?_, ?_⟩
  · rw [decodeBodyRows, if_neg nonempty]
    exact first.append (decode_walk_control scanner.ready)
  · rw [decodeBodyWrites, if_neg nonempty]
    exact scanner.memory.trans (congrArg (fun mem => Rlp.ARM64.applyDecodeWrites i.items.base mem _) writes)
  · rw [rlp_decode, if_neg nonempty]
    exact value
  · have preparation := decode_prepare_trace pc ready.inputRegister ready.tableRegister offset count
      positive ready.sized.2.2.2
    have rest := decode_scan_sites world _ 0 i.bytes.size (Nat.le_refl _) (Nat.zero_le _)
      [] #[] #[] true cursor mode
    simp only [decodeBodyTrace, decodeBodyRows, if_neg nonempty, blockObservations, List.map_append]
    change blockObservations _ ++ blockObservations _ = _ ++ _
    rw [preparation, decode_walk_sites]
    exact congrArg (List.append _) rest

private theorem outputLoan {encoded items : Region} {wireOff : Nat} {bytes : ByteArray} {p : Placement} {s : CPU}
    (size : Sized s.mem.read8 items) :
    DecodeOutputLoan (.decode encoded items wireOff bytes) p items := by
  refine ⟨?_⟩
  intro off aligned room
  have valid := size.1
  have low := size.2.1
  have addr : (items.base+BitVec.ofNat 64 off).toNat % 8 = 0 := by
    unfold Region.Valid at valid
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : off < 2^64),Nat.mod_eq_of_lt (by omega : items.base.toNat+off < 2^64)]
    omega
  have inside (j : Nat) (bound : j < 8) : items.Contains (items.base+BitVec.ofNat 64 off+BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by omega)
  have shared (j : Nat) (bound : j < 8) :
      ∃ r ∈ (Call.decode encoded items wireOff bytes).mutableRegions, r.Contains (items.base+BitVec.ofNat 64 off+BitVec.ofNat 64 j) :=
    ⟨items,by simp [Call.mutableRegions],inside j bound⟩
  exact ⟨⟨addr,fun j h => ⟨⟨items,by simp [Call.mutableRegions,Call.inputs],inside j h⟩,Or.inr (Or.inr (Or.inr (shared j h)))⟩⟩,
    addr,fun j h => Or.inr (shared j h)⟩

private theorem decode_input_header_grant {encoded items : Region} {off n site : Nat} {input : ByteArray}
    {p : Placement} {s : CPU} (base : Addr) (prior : List Addr)
    (layout : ByteListAt s.mem.read8 encoded off input)
    (field : n = 8 ∨ n = 16) :
    EventGrant (.decode encoded items off input) p prior ((readSite site (encoded.base+BitVec.ofNat 64 n)).atBase base) := by
  let c := Call.decode encoded items off input
  have valid := layout.1.1.1
  have align := layout.1.1.2.1
  have start := layout.1.2.1
  have fit := layout.1.2.2.2.1
  have enough : 24 ≤ encoded.bytes := by omega
  have header : (Region.mk encoded.base 24).Valid := by
    unfold Region.Valid at valid ⊢
    change encoded.base.toNat+24 ≤ 2^64
    omega
  have admitted (j : Nat) (h : j < 8) :
      let a := (encoded.base+BitVec.ofNat 64 n)+BitVec.ofNat 64 j
      p.footprint c a ∧ c.inputReadable a := by
    dsimp only
    rw [BitVec.add_assoc,←BitVec.ofNat_add]
    have within : n+j < 24 := by omega
    exact ⟨⟨encoded,by simp [c,Call.inputs],caller_region_contains_offset _ valid _ (by omega)⟩,
      Or.inl (caller_region_contains_offset _ header _ within)⟩
  have aligned : (encoded.base+BitVec.ofNat 64 n).toNat % 8 = 0 := by
    unfold Region.Valid at valid
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64),Nat.mod_eq_of_lt (by omega : encoded.base.toNat+n < 2^64)]
    omega
  apply EventGrant.read (w:=.double)
  · exact ⟨aligned,fun j h => ⟨(admitted j h).1,Or.inl (admitted j h).2⟩⟩
  · intro a member
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp member
    exact .inl (.inl (admitted j (List.mem_range.mp h)).2)

private theorem decode_items_header_grant {encoded items : Region} {off site : Nat} {input : ByteArray}
    {p : Placement} {s : CPU} (base : Addr) (prior : List Addr)
    (sized : Sized s.mem.read8 items) :
    EventGrant (.decode encoded items off input) p prior ((readSite site items.base).atBase base) := by
  have valid := sized.1
  have enough := sized.2.2.1
  have header : (Region.mk items.base 8).Valid := by
    unfold Region.Valid at valid ⊢
    change items.base.toNat+8 ≤ 2^64
    omega
  have grant := ((outputLoan (encoded := encoded) (wireOff := off) (bytes := input) (p := p) sized).word 0 (by decide) (by omega)).1
  apply EventGrant.read (w:=.double)
  · simpa using grant
  · intro a member
    obtain ⟨j,h,rfl⟩ := List.mem_map.mp member
    exact .inl (.inr (caller_region_contains_offset _ header _ (List.mem_range.mp h)))

private theorem decode_setup_block_grants {encoded items : Region} {off : Nat} {input : ByteArray}
    {p : Placement} {s : CPU} (b : DecodeSetupBlock) (base : Addr) (prior : List Addr)
    (layout : ByteListAt s.mem.read8 encoded off input) (sized : Sized s.mem.read8 items) :
    DecodeGrants (.decode encoded items off input) p prior ((b.eventSites encoded.base items.base).map (MeasureEventSite.atBase base)) := by
  apply DecodeGrants.of_events
  intro e hit
  obtain ⟨site,member,rfl⟩ := List.mem_map.mp hit
  cases b <;> simp only [DecodeSetupBlock.eventSites,bareSites,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at member
  case input =>
    rcases member with rfl|rfl|rfl|rfl
    · exact decode_input_header_grant (n:=8) _ _ layout (.inl rfl)
    · exact EventGrant.bare _ _ _ _ _
    · exact decode_input_header_grant (n:=16) _ _ layout (.inr rfl)
    · exact EventGrant.bare _ _ _ _ _
  case capacity =>
    rcases member with rfl|rfl|rfl|rfl|rfl
    · exact EventGrant.bare _ _ _ _ _
    · exact decode_items_header_grant _ _ sized
    all_goals exact EventGrant.bare _ _ _ _ _
  case subtract =>
    rcases member with rfl|rfl <;> exact EventGrant.bare _ _ _ _ _
  case «initialize» =>
    rcases member with rfl|rfl|rfl|rfl <;> exact EventGrant.bare _ _ _ _ _

private theorem decode_setup_grants {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement} {s : CPU}
    (base : Addr) (prior : List Addr) (layout : ByteListAt s.mem.read8 encoded off input) (sized : Sized s.mem.read8 items) :
    DecodeGrants (.decode encoded items off input) p prior (setupTrace base encoded.base items.base items.bytes) := by
  unfold setupTrace
  apply DecodeGrants.append (decode_setup_block_grants .input _ prior layout sized)
  apply DecodeGrants.append (decode_setup_block_grants .capacity _ prior layout sized)
  apply DecodeGrants.append _ (decode_setup_block_grants .initialize _ prior layout sized)
  split
  · exact .nil _ _ _
  · exact decode_setup_block_grants .subtract _ prior layout sized

theorem Input.grants {i : Invocation} {p a s} (ready : Input i p a s) (exit : DecodeExit) :
    DecodeGrants i.call p []
      (decodeBodyTrace p.code.base i.encoded i.items i.offset i.bytes ++ decodeExitTrace p.code.base exit) := by
  have positive := i.admitted.1
  apply DecodeGrants.append
  · unfold decodeBodyTrace
    rw [if_neg (by omega : i.bytes.size ≠ 0)]
    apply DecodeGrants.append (decode_setup_grants _ [] ready.encoded ready.sized)
    exact decode_scan_grants _ _ i.bytes i.items (outputLoan ready.sized)
      (fun j hj => ⟨(ready.wire j hj).2, (ready.wire j hj).1⟩)
      0 i.bytes.size (Nat.le_refl _) (Nat.zero_le _) [] 0 true trivial (Nat.zero_le _)
      (by omega) (by simp) [] (by intro j h; omega)
  · apply decode_bare_grants
    rfl

end Discv5.RLPDecode.RISCV64User
