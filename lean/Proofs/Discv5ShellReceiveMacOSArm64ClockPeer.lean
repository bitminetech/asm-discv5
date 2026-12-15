import Proofs.Discv5ShellReceiveMacOSArm64EndpointPeer

namespace Discv5.ShellReceive.MacOS.ARM64.Clock
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System
open Discv5.ShellSockaddr.ARM64 (Span Within)

private def clockKind (ins : Instr) : Bool :=
  supportedKind ins && match ins with
  | .ldp .W32 .. | .str .. => false
  | _ => true

private theorem main_forms : (instructions .macos).all clockKind = true := by decide +kernel
private theorem import_forms : (importInstructions .macos).all clockKind = true := by decide +kernel

private theorem lookup_kind {words : List (BitVec 32)} {decodedCode : List Instr}
    {base atCode : Address} {mem : Memory} (image : Loaded words atCode mem)
    (decodeAll : words.map decode = decodedCode.map some)
    (supported : decodedCode.all clockKind = true)
    {k : Fin words.length} {ins : Instr}
    (fetched : (program .macos base).fetchMem mem (sitePC atCode k.val) = some ins) :
    clockKind ins = true := by
  have exactDecode := fetch_at decodeAll image (target := .macos) (base := base) k
  rw [fetched] at exactDecode
  rw [Option.some.inj exactDecode]
  have sameSize : words.length = decodedCode.length := by
    simpa only [List.length_map] using congrArg List.length decodeAll
  have available : k.val < decodedCode.length := sameSize ▸ k.isLt
  rw [getElem!_pos decodedCode _ available]
  exact List.all_eq_true.mp supported _ (List.getElem_mem available)

private def loadedMain (s t : State) := Loaded (words .macos) s.pc t.mem
private def loadedImport (s t : State) := Loaded (importWords .macos) (importPC .macos s.pc) t.mem

private theorem region_within {base address : Address} {size : Nat}
    (member : (Region.mk base size).Contains address) : Within base size address := by
  change base.toNat ≤ address.toNat ∧ address.toNat < base.toNat + size at member
  have noWrap := address.isLt
  have bounded : address.toNat - base.toNat < size := by omega
  have difference : address.toNat - base.toNat < 2^64 := by omega
  have sum : base.toNat + (address.toNat - base.toNat) = address.toNat := by omega
  refine ⟨address.toNat - base.toNat, bounded, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt difference, sum,
    Nat.mod_eq_of_lt noWrap]

private theorem site_kind {s u : State} {api : Address} {ins : Instr}
    (entry : Entry .macos api s) (main : loadedMain s u) (stub : loadedImport s u)
    (found : (program .macos s.pc).fetchMem u.mem u.pc = some ins)
    (inside : (mainRegion .macos {u with pc := s.pc}).Contains u.pc ∨
      (importRegion .macos {u with pc := s.pc}).Contains u.pc) :
    clockKind ins = true := by
  have aligned := aligned_fetch found
  cases inside with
  | inl code =>
    have start := (main ⟨0, by decide⟩).1
    change (s.pc + 0#64).toNat % 4 = 0 at start
    rw [BitVec.add_zero] at start
    have valid : Region.Valid ⟨s.pc, 60⟩ := entry.mainValid
    have within : Within s.pc 60 u.pc := region_within code
    obtain ⟨i, pc⟩ := site_of_pc (count := 15) valid start aligned within
    have atSite : u.pc = sitePC s.pc i.val := pc
    rw [atSite] at found
    exact lookup_kind main (decoded .macos) main_forms (k := ⟨i.val,i.isLt⟩) found
  | inr code =>
    have start := (stub ⟨0, by decide⟩).1
    change (importPC .macos s.pc + 0#64).toNat % 4 = 0 at start
    rw [BitVec.add_zero] at start
    have valid : Region.Valid ⟨importPC .macos s.pc, 12⟩ := entry.importValid
    have within : Within (importPC .macos s.pc) 12 u.pc := region_within code
    obtain ⟨i, pc⟩ := site_of_pc (count := 3) valid start aligned within
    have atSite : u.pc = sitePC (importPC .macos s.pc) i.val := pc
    rw [atSite] at found
    exact lookup_kind stub (import_decoded .macos) import_forms (k := ⟨i.val,i.isLt⟩) found

private theorem observation_agrees (ins : Instr) (s : State) (kind : clockKind ins = true) :
    (Discv5.ShellSockaddr.ARM64.observe ins s).read = (observe ins s).read ∧
      (Discv5.ShellSockaddr.ARM64.observe ins s).write = (observe ins s).write := by
  cases ins <;> try exact ⟨rfl,rfl⟩
  case ldp width sign a b addr =>
    cases width <;> cases sign <;> simp [clockKind, supportedKind] at kind
    exact ⟨rfl,rfl⟩
  case stp width a b addr =>
    cases width <;> simp [clockKind, supportedKind] at kind
    exact ⟨rfl,rfl⟩
  case str width src addr => simp [clockKind] at kind

private theorem clock_observe_patch (ins : Instr) (s : State) (a : Address) (b : BitVec 8) :
    observe ins (patch s a b) = observe ins s := by
  cases ins <;> simp [observe, patch_addr, patch_pc]

private theorem clock_loaded_preserved {api : Address} {entry s : State} {ins : Instr}
    {codeWords : List (BitVec 32)} {start : Address}
    (programImage : Loaded codeWords start s.mem)
    (checked : Entry .macos api entry)
    (outside : ∀ i : Fin codeWords.length, ∀ j < 4,
      (mainRegion .macos entry).Contains (sitePC start i.val + BitVec.ofNat 64 j) ∨
      (importRegion .macos entry).Contains (sitePC start i.val + BitVec.ofNat 64 j))
    (kind : clockKind ins = true) (safe : Granted .macos api entry (observe ins s)) :
    Loaded codeWords start ((program .macos entry.pc).evalInst ins s).mem := by
  intro i
  obtain ⟨align, readable, word⟩ := programImage i
  have stable (j : Nat) (small : j < 4) :
      ((program .macos entry.pc).evalInst ins s).mem.cells (sitePC start i.val + BitVec.ofNat 64 j) =
        s.mem.cells (sitePC start i.val + BitVec.ofNat 64 j) := by
    apply supported_memory_frame _ _ _ _ (Bool.and_eq_true_iff.mp kind).1
    intro p n written ix inside same
    have clockWrite := ((observation_agrees ins s kind).2).symm.trans written
    have writeRegion := (safe.2.2.1 p n clockWrite).1 ix inside
    obtain ⟨off, bound, atAddress⟩ := writeRegion
    have locations := checked.stackApart (sitePC start i.val + BitVec.ofNat 64 j)
      ⟨off, bound, same ▸ atAddress⟩
    exact (outside i j small).elim locations.1 locations.2.1
  exact ⟨align, (Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ stable).trans readable,
    (Discv5.ENREndpoint.ARM64.read32_same _ stable).trans word⟩

private theorem code_site_member {base : Address} {count : Nat}
    (valid : Region.Valid ⟨base, 4 * count⟩) {i : Nat} (instruction : i < count)
    {j : Nat} (byte : j < 4) :
    (Region.mk base (4 * count)).Contains (sitePC base i + BitVec.ofNat 64 j) := by
  rw [sitePC, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Discv5.Bucket.ARM64.offset_in valid (by change 4 * i + j < 4 * count; omega)

theorem clock_prefix_commute {api : Address} {c : Discv5.ShellNow.ARM64.System.Completion}
    {entry first last : State} {trace : List Observation} {a : Address}
    (checked : Entry .macos api entry)
    (run : Segment .macos entry.pc api (continuation entry) c first trace last)
    (main : loadedMain entry first) (stub : loadedImport entry first)
    (safe : ∀ event ∈ trace, Granted .macos api entry event)
    (codeApart : Apart a entry.pc 60)
    (stubApart : Apart a (importPC .macos entry.pc) 12)
    (slotApart : Apart a (slot .macos entry.pc) 8)
    (stackApart : Apart a (stack entry) 64) (b : BitVec 8) :
    Segment .macos entry.pc api (continuation entry) c (patch first a b) trace (patch last a b) := by
  induction run with
  | empty => exact .empty _
  | @instruction s t ins remaining running away ordinary inCode fetched suffix ih =>
    have kind := site_kind checked main stub fetched inCode
    have grant := safe (observe ins s) (List.mem_cons_self ..)
    have fetchedApart : Apart a s.pc 4 := by
      have noCall : (observe ins s).call = none := by
        unfold observe; split <;> rfl
      have spans := (grant.1 noCall).1
      have address : (observe ins s).pc = s.pc := by unfold observe; split <;> rfl
      rw [address] at spans
      exact spans.elim (subspan_apart codeApart) (subspan_apart stubApart)
    have lookup := (patch_fetch (program .macos entry.pc) s a b fetchedApart).trans fetched
    have reads p n (access : (Discv5.ShellSockaddr.ARM64.observe ins s).read = some (p, n)) : Apart a p n := by
      have found := (observation_agrees ins s kind).1.symm.trans access
      exact (grant.2.1 p n found).1.elim (subspan_apart stackApart) (subspan_apart slotApart)
    have writes p n (access : (Discv5.ShellSockaddr.ARM64.observe ins s).write = some (p, n)) : Apart a p n :=
      subspan_apart stackApart (grant.2.2.1 p n ((observation_agrees ins s kind).2.symm.trans access)).1
    have state := supported_patch (program .macos entry.pc) s a b ins
      (Bool.and_eq_true_iff.mp kind).1 reads writes
    have stableMain := clock_loaded_preserved main checked
      (fun i j small => Or.inl (code_site_member checked.mainValid i.isLt small)) kind grant
    have stableStub := clock_loaded_preserved stub checked
      (fun i j small => Or.inr (code_site_member checked.importValid i.isLt small)) kind grant
    have tail := ih stableMain stableStub (fun event mem => safe event (List.mem_cons_of_mem _ mem))
    rw [← state] at tail
    rw [← clock_observe_patch ins s a b]
    exact .instruction running away ordinary inCode lookup tail
  | @boundary s t remaining running away atAPI permitted link suffix ih =>
    have stableMain : loadedMain entry (c.stateFor .macos s) := main
    have stableStub : loadedImport entry (c.stateFor .macos s) := stub
    have tail := ih stableMain stableStub (fun event mem => safe event (List.mem_cons_of_mem _ mem))
    exact .boundary running away atAPI permitted link tail

theorem prefix_patch {api : Address} {c : Discv5.ShellNow.ARM64.System.Completion}
    {start last : State} {trace : List Observation} {a : Address}
    (entry : Entry .macos api start)
    (run : Segment .macos start.pc api (continuation start) c start trace last)
    (codeApart : Apart a start.pc 60)
    (stubApart : Apart a (importPC .macos start.pc) 12)
    (slotApart : Apart a (slot .macos start.pc) 8)
    (stackApart : Apart a (stack start) 64) (b : BitVec 8) :
    Segment .macos start.pc api (continuation start) c (patch start a b) trace (patch last a b) :=
  clock_prefix_commute entry run entry.main entry.imported (prefix_scope entry run).2
    codeApart stubApart slotApart stackApart b

end Discv5.ShellReceive.MacOS.ARM64.Clock
