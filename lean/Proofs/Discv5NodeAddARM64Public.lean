import Models.Discv5NodeAddARM64Contract
import Proofs.Discv5NodeAddARM64LoanRetire

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)
open Discv5.EntrySet.ARM64 (piece read_piece within_piece)
open Discv5.Bucket.ARM64 (offset_in write64_bytes wordBytes)
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500

theorem public_endpoint_child_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) :
    Discv5.ENREndpoint.ARM64.PublicEq (endpointLinked a) (endpointLinked b) := by
  refine ⟨?_, ?_, ?_, ?_, same.endpointLayout4, same.endpointLayout6,
    same.endpointSpecific6, same.endpointInherit4, same.endpointPort4Zero, same.endpointPort6Zero⟩
  · change childPC a.pc .endpoint = childPC b.pc .endpoint
    rw [same.pc]
  · change enrBase a = enrBase b
    exact same.enrAddress
  · change endpointBase a = endpointBase b
    simp [endpointBase, privateSP, same.sp]
  · change sitePC a.pc 12 + 4#64 = sitePC b.pc 12 + 4#64
    rw [same.pc]

theorem public_endpoint_trace_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right) {af bf : State} {ta tb : List (Observation .endpoint)}
    (doneA : Discv5.ENREndpoint.ARM64.Completed (endpointLinked a) af ta)
    (doneB : Discv5.ENREndpoint.ARM64.Completed (endpointLinked b) bf tb) : ta = tb ∧ af.pc = bf.pc := by
  exact children.endpoint.publicTrace _ _ _ _ _ _ (endpoint_entry entryA) (endpoint_entry entryB)
    (public_endpoint_child_agrees same) doneA doneB

theorem public_equal_child_agrees {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) :
    Discv5.Requirements.ByteEqual.ARM64.PublicEq (equalLinked a ua) (equalLinked b ub) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change childPC a.pc .equal = childPC b.pc .equal
    rw [same.pc]
  · change (localKey a).base = (localKey b).base
    simp [localKey, Discv5.EntrySet.ARM64.piece, stateHeader, same.stateAddress]
  · change enrBase a = enrBase b
    exact same.enrAddress
  · rfl
  · change sitePC a.pc 18 + 4#64 = sitePC b.pc 18 + 4#64
    rw [same.pc]

theorem public_equal_trace_agrees {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (phaseA : EndpointPhase a ua left) (phaseB : EndpointPhase b ub right)
    (same : PublicEq a b left right) {af bf : State} {ta tb : List (Observation .equal)}
    (doneA : Discv5.Requirements.ByteEqual.ARM64.Completed (equalLinked a ua) af ta)
    (doneB : Discv5.Requirements.ByteEqual.ARM64.Completed (equalLinked b ub) bf tb) : ta = tb := by
  exact children.equal.publicTrace _ _ _ _ _ _ (equal_entry entryA phaseA) (equal_entry entryB phaseB)
    (public_equal_child_agrees same) doneA doneB

theorem search_agrees (left right : Nat → Discv5.NodeFind.Slot) (needle : Nat → BitVec 8)
    (n start : Nat) (equal : ∀ i, start ≤ i → i < start+n → Discv5.NodeFind.qualifies needle (left i) = Discv5.NodeFind.qualifies needle (right i)) :
    Discv5.NodeFind.search left needle start n = Discv5.NodeFind.search right needle start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [Discv5.NodeFind.search]
    rw [equal start (by omega) (by omega)]
    split
    · rfl
    · exact ih (start+1) (by intro i lower upper; exact equal i (by omega) (by omega))

theorem search_public_agrees (a b : State) (left right : EthLib.Networking.Enr.Enr)
    (same : PublicEq a b left right) (n start : Nat) (bound : start+n ≤ Discv5.NodeFind.slotCount) :
      Discv5.NodeFind.search (fun i => ((view a).slots i).findView) (idBytes (decodedRecord a left).id) start n =
      Discv5.NodeFind.search (fun i => ((view b).slots i).findView) (idBytes (decodedRecord b right).id) start n := by
  rw [same.nodeId]
  apply search_agrees
  intro i lower upper
  have fields := same.slots i (by change i<442; change start+n≤442 at bound; omega)
  unfold Slot.findView Discv5.NodeFind.qualifies
  dsimp only
  by_cases free : ((view a).slots i).marker = 0#8
  · simp [free,fields.marker.symm]
  · rw [fields.marker,fields.identifier free]

theorem public_find_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) : findIndex a left = findIndex b right := by
  exact search_public_agrees a b left right same Discv5.NodeFind.slotCount 0 (by simp)

theorem public_bucket_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) : selectedBucket a left = selectedBucket b right := by
  simp only [selectedBucket,same.localId,same.nodeId]

theorem public_counts_agree {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) (bucket kind : Address) :
    countView a bucket kind = countView b bucket kind := by
  unfold countView Discv5.Reference.NodeCount.count
  exact scan_agrees _ _ bucket kind Discv5.Reference.NodeCount.slots (by
    intro i inside
    have fields := same.slots i inside
    simp [Slot.countView,fields.marker,fields.bucket,fields.added])

theorem public_selection_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) (bucket : Address) :
    chosenKind a bucket = chosenKind b bucket ∧ chosenSlot a bucket = chosenSlot b bucket := by
  simp [chosenKind,chosenSlot,public_counts_agree same]

theorem public_ip_slots_agree {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) : ipSlots (view a) = ipSlots (view b) := by
  unfold ipSlots
  apply List.map_congr_left
  intro i member
  have inside : i < Discv5.Reference.NodeCount.slots := List.mem_range.mp member
  have fields := same.slots i inside
  simp only [slotAddress,same.tableAddress,fields.marker,fields.bucket,fields.endpoint]

theorem public_fits_agree {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) (bucket excluded : Address) :
    fits (view a) (expectedEndpoint a) bucket excluded = fits (view b) (expectedEndpoint b) bucket excluded := by
  unfold fits
  rw [same.policy,same.endpoint,public_ip_slots_agree same]

theorem public_known_permitted_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) (i : Nat) (inside : i < Discv5.Reference.NodeCount.slots) :
    knownPermitted a i = knownPermitted b i := by
  unfold knownPermitted
  rw [(same.slots i inside).bucket]
  have addresses : slotAddress (view a) i = slotAddress (view b) i := by
    unfold slotAddress Discv5.Reference.NodeCount.slotAddress
    rw [same.tableAddress]
  rw [addresses,public_fits_agree same]

theorem public_endpoint_available_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (same : PublicEq a b left right) :
    (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields a.mem (enrBase a))).1 =
      (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields b.mem (enrBase b))).1 := by
  obtain ⟨ip4,ip6,udp4,udp6,layoutA⟩ := entryA.endpointFields
  obtain ⟨ip4,ip6,udp4,udp6,layoutB⟩ := entryB.endpointFields
  have eq := (udp_projection_eq layoutA).symm.trans (same.endpointProjection.trans (udp_projection_eq layoutB))
  exact congrArg Prod.fst (Except.ok.inj eq)

theorem public_reference_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (same : PublicEq a b left right) :
    reference (view a) (decodedRecord a left) = reference (view b) (decodedRecord b right) := by
  rw [reference_route entryA,reference_route entryB,public_endpoint_available_agrees entryA entryB same,
    same.localId,same.nodeId,public_find_agrees same]
  split
  · rfl
  · cases found : findIndex b right with
    | none =>
      rw [public_bucket_agrees same,public_fits_agree same]
      have selections := public_selection_agrees same (selectedBucket b right)
      rw [selections.1,selections.2,same.endpoint]
    | some i =>
      simp only
      have fit : i < Discv5.Reference.NodeCount.slots := by
        have h := find_in_range (table:=(view b)) (record:=decodedRecord b right) found
        exact h
      rw [(same.slots i fit).sequence,same.sequence,public_known_permitted_agrees same i fit,same.endpoint]

theorem public_find_child_agrees {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right)
    (phaseA : SelfPhase a ua left) (phaseB : SelfPhase b ub right)
    (same : PublicEq a b left right) :
    Discv5.NodeFind.ARM64.PublicEq (findLinked a ua) (findLinked b ub) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change childPC a.pc .find = childPC b.pc .find
    rw [same.pc]
  · change ua.sp - 96#64 = ub.sp - 96#64
    rw [phaseA.sp, phaseB.sp, privateSP, privateSP, same.sp]
  · change sitePC a.pc 24 + 4#64 = sitePC b.pc 24 + 4#64
    rw [same.pc]
  · change scratchBase a + 8#64 = scratchBase b + 8#64
    rw [same.scratch]
  · change enrBase a = enrBase b
    exact same.enrAddress
  · rw [find_table entryA phaseA, find_table entryB phaseB]
    exact same.tableAddress
  · intro i inside
    rw [find_table entryA phaseA, find_table entryB phaseB, find_slot_address, find_slot_address]
    have markerA : ua.mem.read8 (slotAddress (view a) i + 104#64) =
        a.mem.read8 (slotAddress (view a) i + 104#64) := by
      unfold Memory.read8
      rw [phaseA.frame.regionCells entryA (r := tableLoan a) (by simp [readRegions]) (table_not_stack a)
        (table_byte entryA inside (by decide : 104 < 448))]
    have markerB : ub.mem.read8 (slotAddress (view b) i + 104#64) =
        b.mem.read8 (slotAddress (view b) i + 104#64) := by
      unfold Memory.read8
      rw [phaseB.frame.regionCells entryB (r := tableLoan b) (by simp [readRegions]) (table_not_stack b)
        (table_byte entryB inside (by decide : 104 < 448))]
    change (ua.mem.read8 (slotAddress (view a) i+104#64) != 0#8) =
      (ub.mem.read8 (slotAddress (view b) i+104#64) != 0#8)
    rw [markerA,markerB]
    change (((view a).slots i).marker != 0#8) = (((view b).slots i).marker != 0#8)
    rw [(same.slots i inside).marker]
  · unfold Discv5.NodeFind.reference
    rw [find_search entryA phaseA 0 Discv5.NodeFind.slotCount (by decide),
      find_search entryB phaseB 0 Discv5.NodeFind.slotCount (by decide)]
    exact public_find_agrees same

theorem public_find_trace_agrees {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (phaseA : SelfPhase a ua left) (phaseB : SelfPhase b ub right)
    (same : PublicEq a b left right) {af bf : State} {ta tb : List (Observation .find)}
    (doneA : Discv5.NodeFind.ARM64.Completed (findLinked a ua) af ta)
    (doneB : Discv5.NodeFind.ARM64.Completed (findLinked b ub) bf tb) : ta = tb ∧ af.pc = bf.pc := by
  exact children.find.publicTrace _ _ _ _ _ _ (find_entry entryA phaseA) (find_entry entryB phaseB)
    (public_find_child_agrees entryA entryB phaseA phaseB same) doneA doneB

theorem node_id_words_agree {m n : Memory} {p q : Address}
    (same : Discv5.LogDistance.ARM64.readNodeId m p = Discv5.LogDistance.ARM64.readNodeId n q)
    {i : Nat} (inside : i < 4) :
    Discv5.LogDistance.ARM64.idWord m p i = Discv5.LogDistance.ARM64.idWord n q i := by
  unfold Discv5.LogDistance.ARM64.readNodeId at same
  have inject {m n : Nat} {a b : BitVec m} {c d : BitVec n} : a ++ c = b ++ d ↔ a = b ∧ c = d := by
    constructor
    · intro h
      exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (fun x : BitVec (m+n) => x.extractLsb' n m) h,
        by simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (fun x : BitVec (m+n) => x.extractLsb' 0 n) h⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  simp only [inject] at same
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with h | h | h | h <;> subst i <;> simp_all

theorem public_bucket_child_agrees {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right)
    (phaseA : RoutePhase a ua left) (phaseB : RoutePhase b ub right)
    (same : PublicEq a b left right) :
    Discv5.Bucket.ARM64.SamePublic (bucketLinked a ua) (bucketLinked b ub) := by
  have localA := phaseA.frame.id_stable entryA (r:=stateHeader a) (by simp [readRegions])
    (prefix_not_stack a) 72 (by change 72+32≤2096; decide)
  have localB := phaseB.frame.id_stable entryB (r:=stateHeader b) (by simp [readRegions])
    (prefix_not_stack b) 72 (by change 72+32≤2096; decide)
  have remoteA := phaseA.frame.id_stable entryA (r:=enrInput a) (by simp [readRegions])
    (enr_not_stack a) 0 (by change 32≤128; decide)
  have remoteB := phaseB.frame.id_stable entryB (r:=enrInput b) (by simp [readRegions])
    (enr_not_stack b) 0 (by change 32≤128; decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change childPC a.pc .bucket = childPC b.pc .bucket
    rw [same.pc]
  · change ua.sp - 96#64 = ub.sp - 96#64
    rw [phaseA.sp, phaseB.sp, privateSP, privateSP, same.sp]
  · change sitePC a.pc 42 + 4#64 = sitePC b.pc 42 + 4#64
    rw [same.pc]
  · change stateBase a + 72#64 = stateBase b + 72#64
    rw [same.stateAddress]
  · change enrBase a = enrBase b
    exact same.enrAddress
  · intro i inside
    constructor
    · apply node_id_words_agree _ inside
      change Discv5.LogDistance.ARM64.readNodeId ua.mem (stateBase a + 72#64) =
        Discv5.LogDistance.ARM64.readNodeId ub.mem (stateBase b + 72#64)
      exact localA.trans (same.localId.trans localB.symm)
    · apply node_id_words_agree _ inside
      change Discv5.LogDistance.ARM64.readNodeId ua.mem (enrBase a) =
        Discv5.LogDistance.ARM64.readNodeId ub.mem (enrBase b)
      simp only [BitVec.add_zero] at remoteA remoteB
      have ids : Discv5.LogDistance.ARM64.readNodeId a.mem (enrBase a) =
          Discv5.LogDistance.ARM64.readNodeId b.mem (enrBase b) := same.nodeId
      exact remoteA.trans (ids.trans remoteB.symm)

theorem public_bucket_trace_agrees {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (phaseA : RoutePhase a ua left) (phaseB : RoutePhase b ub right)
    (same : PublicEq a b left right) {af bf : State} {ta tb : List (Observation .bucket)}
    (doneA : Discv5.Bucket.ARM64.Completed (bucketLinked a ua) af ta)
    (doneB : Discv5.Bucket.ARM64.Completed (bucketLinked b ub) bf tb) : ta = tb := by
  exact children.bucket.publicTrace _ _ _ _ _ _ (bucket_entry entryA phaseA) (bucket_entry entryB phaseB)
    (public_bucket_child_agrees entryA entryB phaseA phaseB same) doneA doneB

theorem public_count_child_agrees {a b va vb : State} {left right : EthLib.Networking.Enr.Enr}
    {next : Site} (entryA : Entry a left) (entryB : Entry b right)
    (setupA : CountSetup a va next) (setupB : CountSetup b vb next)
    (same : PublicEq a b left right)
    (bucket : va.readReg64 .x1 = vb.readReg64 .x1)
    (kind : va.readReg64 .x2 = vb.readReg64 .x2) :
    Discv5.Requirements.NodeCount.ARM64.PublicEq va vb := by
  refine ⟨?_, ?_, ?_, bucket, kind, ?_, ?_⟩
  · rw [setupA.pc, setupB.pc, same.pc]
  · exact setupA.ctx.trans (same.scratch.trans setupB.ctx.symm)
  · exact (count_table entryA setupA).trans (same.tableAddress.trans (count_table entryB setupB).symm)
  · exact setupA.link.trans ((congrArg (fun p => sitePC p next) same.pc).trans setupB.link.symm)
  · intro i inside
    rw [count_slot entryA setupA inside, count_slot entryB setupB inside]
    have fields := same.slots i inside
    simp [Slot.countView,fields.marker,fields.bucket,fields.added]

theorem public_count_trace_agrees {a b va vb : State} {left right : EthLib.Networking.Enr.Enr}
    {next : Site} (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (setupA : CountSetup a va next) (setupB : CountSetup b vb next)
    (same : PublicEq a b left right)
    (bucket : va.readReg64 .x1 = vb.readReg64 .x1)
    (kind : va.readReg64 .x2 = vb.readReg64 .x2)
    {af bf : State} {ta tb : List (Observation .count)}
    (doneA : Discv5.Requirements.NodeCount.ARM64.Completed va af ta)
    (doneB : Discv5.Requirements.NodeCount.ARM64.Completed vb bf tb) : ta = tb := by
  exact children.count.publicTrace _ _ _ _ _ _ (count_entry entryA setupA) (count_entry entryB setupB)
    (public_count_child_agrees entryA entryB setupA setupB same bucket kind) doneA doneB

theorem public_fits_child_agrees {a b va vb : State} {left right : EthLib.Networking.Enr.Enr}
    {next : Site} (entryA : Entry a left) (entryB : Entry b right)
    (setupA : FitsSetup a va left next) (setupB : FitsSetup b vb right next)
    (same : PublicEq a b left right)
    (bucket : va.readReg64 .x2 = vb.readReg64 .x2)
    (excluded : va.readReg64 .x3 = vb.readReg64 .x3) :
    Discv5.IPFits.ARM64.PublicEq va vb := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, bucket, excluded, ?_⟩
  · rw [setupA.pc,setupB.pc,same.pc]
  · rw [setupA.sp,setupB.sp,privateSP,privateSP,same.sp]
  · exact setupA.link.trans ((congrArg (fun p => sitePC p next) same.pc).trans setupB.link.symm)
  · change va.readReg64 .x0 + 8#64 = vb.readReg64 .x0 + 8#64
    rw [setupA.context,setupB.context,same.scratch]
  · exact (fits_stateBase entryA setupA).trans (same.stateAddress.trans (fits_stateBase entryB setupB).symm)
  · change va.readReg64 .x1 = vb.readReg64 .x1
    rw [setupA.candidate,setupB.candidate,endpointBase,endpointBase,privateSP,privateSP,same.sp]
  · rw [fits_policy entryA setupA,fits_policy entryB setupB,same.policy]
  · rw [fits_candidate setupA,fits_candidate setupB]
    change subnetEndpoint (expectedEndpoint a) = subnetEndpoint (expectedEndpoint b)
    rw [same.endpoint]
  · intro i inside
    rw [fits_slot entryA setupA inside,fits_slot entryB setupB inside]
    have fields := same.slots i inside
    simp only [slotAddress,same.tableAddress,fields.marker,fields.bucket,fields.endpoint]

theorem public_fits_trace_agrees {a b va vb : State} {left right : EthLib.Networking.Enr.Enr}
    {next : Site} (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (setupA : FitsSetup a va left next) (setupB : FitsSetup b vb right next)
    (same : PublicEq a b left right)
    (bucket : va.readReg64 .x2 = vb.readReg64 .x2)
    (excluded : va.readReg64 .x3 = vb.readReg64 .x3)
    {af bf : State} {ta tb : List (Observation .fits)}
    (doneA : Discv5.IPFits.ARM64.Completed va af ta)
    (doneB : Discv5.IPFits.ARM64.Completed vb bf tb) : ta = tb := by
  exact children.fits.publicTrace _ _ _ _ _ _ (fits_entry entryA setupA) (fits_entry entryB setupB)
    (public_fits_child_agrees entryA entryB setupA setupB same bucket excluded) doneA doneB |>.1

theorem public_copy_child_agrees {a b va vb : State} {left right : EthLib.Networking.Enr.Enr}
    {i off : Nat} {srcA srcB : Region} {next : Site}
    (setupA : CopySetup a va i off srcA next) (setupB : CopySetup b vb i off srcB next)
    (same : PublicEq a b left right) (source : srcA.base = srcB.base) (size : srcA.size = srcB.size) :
    Discv5.Copy.ARM64.PublicEq va vb := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [setupA.pc,setupB.pc,same.pc]
  · change va.readReg64 .x0 = vb.readReg64 .x0
    rw [setupA.destination,setupB.destination]
    simp only [slotAddress,same.tableAddress]
  · exact setupA.source.trans (source.trans setupB.source.symm)
  · exact setupA.size.trans (size.trans setupB.size.symm)
  · rw [setupA.sp,setupB.sp,privateSP,privateSP,same.sp]
  · exact setupA.link.trans ((congrArg (fun p => sitePC p next) same.pc).trans setupB.link.symm)

theorem public_copy_trace_agrees {a b va vb : State} {left right : EthLib.Networking.Enr.Enr}
    {i off : Nat} {srcA srcB : Region} {next : Site}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (fit : i<442) (spaceA : off+srcA.size≤448) (spaceB : off+srcB.size≤448) (base : off<448)
    (setupA : CopySetup a va i off srcA next) (setupB : CopySetup b vb i off srcB next)
    (same : PublicEq a b left right) (source : srcA.base = srcB.base) (size : srcA.size = srcB.size)
    {af bf : State} {ta tb : List (Observation .copy)}
    (doneA : Discv5.Copy.ARM64.Completed va af ta) (doneB : Discv5.Copy.ARM64.Completed vb bf tb) : ta = tb := by
  exact (children.copy.publicTrace _ _ _ _ _ _ (copy_entry entryA fit spaceA base setupA)
    (copy_entry entryB fit spaceB base setupB) (public_copy_child_agrees setupA setupB same source size) doneA doneB).1

theorem zero_linked_destination (s u : State) (i : Nat) :
    Discv5.Zero.ARM64.destination (zeroLinked s u i) = slotAddress (view s) i := by
  simp [Discv5.Zero.ARM64.destination, zeroLinked, linked, Discv5.Model.NodeCount.ARM64.writeAt,
    State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]

theorem zero_linked_size (s u : State) (i : Nat) :
    Discv5.Zero.ARM64.size (zeroLinked s u i) = 448 := by
  simp [Discv5.Zero.ARM64.size, zeroLinked, linked, Discv5.Model.NodeCount.ARM64.writeAt,
    State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]

theorem zero_linked_continuation (s u : State) (i : Nat) :
    Discv5.Zero.ARM64.continuation (zeroLinked s u i) = sitePC s.pc 72 + 4#64 := by
  simp [Discv5.Zero.ARM64.continuation, zeroLinked, linked, Discv5.Model.NodeCount.ARM64.writeAt,
    State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]

theorem public_zero_child_agrees {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    {bucketA bucketB : Address} (phaseA : Selected a ua bucketA) (phaseB : Selected b ub bucketB)
    (same : PublicEq a b left right) (i : Nat) :
    Discv5.Zero.ARM64.PublicEq (zeroLinked a ua i) (zeroLinked b ub i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change childPC a.pc .zero = childPC b.pc .zero
    rw [same.pc]
  · rw [zero_linked_destination,zero_linked_destination]
    simp only [slotAddress,same.tableAddress]
  · rw [zero_linked_size,zero_linked_size]
  · change ua.sp = ub.sp
    rw [phaseA.sp,phaseB.sp,privateSP,privateSP,same.sp]
  · rw [zero_linked_continuation,zero_linked_continuation,same.pc]

theorem public_zero_trace_agrees {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    {bucketA bucketB : Address} (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (phaseA : Selected a ua bucketA) (phaseB : Selected b ub bucketB)
    (same : PublicEq a b left right) {i : Nat}
    (chosenA : chosenSlot a bucketA = some i) (chosenB : chosenSlot b bucketB = some i)
    {af bf : State} {ta tb : List (Observation .zero)}
    (doneA : Discv5.Zero.ARM64.Completed (zeroLinked a ua i) af ta)
    (doneB : Discv5.Zero.ARM64.Completed (zeroLinked b ub i) bf tb) : ta = tb := by
  exact children.zero.publicTrace _ _ _ _ _ _ (zero_entry entryA phaseA chosenA)
    (zero_entry entryB phaseB chosenB) (public_zero_child_agrees phaseA phaseB same i) doneA doneB

theorem count_linked_bucket (s u : State) (enr : EthLib.Networking.Enr.Enr) (start : Nat) (tag : BitVec 16) :
    (countLinked s u enr start tag).readReg64 .x1 = selectedBucket s enr := by
  simp [countLinked, linked, Discv5.Model.NodeCount.ARM64.writeAt,
    State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]

theorem count_linked_kind (s u : State) (enr : EthLib.Networking.Enr.Enr) (start : Nat) (tag : BitVec 16) :
    (countLinked s u enr start tag).readReg64 .x2 = tag.zeroExtend 64 := by
  simp [countLinked, linked, Discv5.Model.NodeCount.ARM64.writeAt,
    State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]

theorem public_count_linked_arguments_agree {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) (start : Nat) (tag : BitVec 16) :
    (countLinked a ua left start tag).readReg64 .x1 = (countLinked b ub right start tag).readReg64 .x1 ∧
    (countLinked a ua left start tag).readReg64 .x2 = (countLinked b ub right start tag).readReg64 .x2 := by
  constructor
  · rw [count_linked_bucket,count_linked_bucket,public_bucket_agrees same]
  · rw [count_linked_kind,count_linked_kind]

theorem known_fits_linked_arguments (s u : State) (enr : EthLib.Networking.Enr.Enr) (i : Nat) :
    (knownFitsLinked s u enr i).readReg64 .x2 = (((view s).slots i).bucket.zeroExtend 64) ∧
    (knownFitsLinked s u enr i).readReg64 .x3 = slotAddress (view s) i := by
  simp [knownFitsLinked, linked, Discv5.Model.NodeCount.ARM64.writeAt,
    State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]

theorem new_fits_linked_arguments (s u : State) (enr : EthLib.Networking.Enr.Enr) :
    (newFitsLinked s u enr).readReg64 .x2 = selectedBucket s enr ∧
    (newFitsLinked s u enr).readReg64 .x3 = 0#64 := by
  simp [newFitsLinked, linked, Discv5.Model.NodeCount.ARM64.writeAt,
    State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]

theorem public_known_fits_arguments_agree {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) {i : Nat} (inside : i<442) :
    (knownFitsLinked a ua left i).readReg64 .x2 = (knownFitsLinked b ub right i).readReg64 .x2 ∧
    (knownFitsLinked a ua left i).readReg64 .x3 = (knownFitsLinked b ub right i).readReg64 .x3 := by
  obtain ⟨a2,a3⟩ := known_fits_linked_arguments a ua left i
  obtain ⟨b2,b3⟩ := known_fits_linked_arguments b ub right i
  rw [a2,a3,b2,b3,(same.slots i inside).bucket]
  simp only [slotAddress,same.tableAddress, and_self]

theorem public_new_fits_arguments_agree {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) :
    (newFitsLinked a ua left).readReg64 .x2 = (newFitsLinked b ub right).readReg64 .x2 ∧
    (newFitsLinked a ua left).readReg64 .x3 = (newFitsLinked b ub right).readReg64 .x3 := by
  obtain ⟨a2,a3⟩ := new_fits_linked_arguments a ua left
  obtain ⟨b2,b3⟩ := new_fits_linked_arguments b ub right
  rw [a2,a3,b2,b3,public_bucket_agrees same]
  exact ⟨rfl,rfl⟩

theorem public_copy_sources_agree {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) :
    Discv5.EntrySet.ARM64.piece (enrInput a) 0 32 = Discv5.EntrySet.ARM64.piece (enrInput b) 0 32 ∧
    Discv5.EntrySet.ARM64.piece (enrInput a) 32 33 = Discv5.EntrySet.ARM64.piece (enrInput b) 32 33 ∧
    endpointSpill a = endpointSpill b ∧ recordPayload a = recordPayload b := by
  simp [Discv5.EntrySet.ARM64.piece,enrInput,endpointSpill,endpointBase,privateSP,recordPayload,
    same.enrAddress,same.sp,same.payloadAddress,same.recordLength]

theorem public_fixed_traces_agree {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) :
    setupEvents a = setupEvents b ∧ finishTrace a = finishTrace b ∧ ∀ i, marked a i = marked b i := by
  have saves : ∀ n, saveEvents a n = saveEvents b n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [saveEvents, ih, same.pc, privateSP, same.sp]
  have restores : ∀ n, restoreTrace a n = restoreTrace b n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [restoreTrace, ih, restoreAccess, same.pc, privateSP, same.sp]
  refine ⟨?_, ?_, ?_⟩
  · simp only [setupEvents,saves,marked,same.pc,privateSP,same.sp]
  · simp only [finishTrace,restores,marked,same.pc,privateSP,same.sp]
  · intro i
    simp only [marked,same.pc]

theorem missing_endpoint_trace_witness {s : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (missing : ∃ ep, udpProjection enr = .ok (0#64,ep)) :
    ∃ t trace, Discv5.ENREndpoint.ARM64.Completed (endpointLinked s) t trace ∧
      ∃ final, Completed s final
        (setupEvents s ++ (([7,8,9,10,11,12].map (marked s) ++ trace.map (Event.child .endpoint)) ++
          ([marked s 13] ++ finishTrace s))) := by
  obtain ⟨v,trace,first,phase,_,childDone⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ep,unknown⟩ := missing
  have result : v.readReg64 .x0 = 0#64 :=
    congrArg Prod.fst (Except.ok.inj (phase.typed.symm.trans unknown))
  let w := v.setPC (sitePC s.pc 104)
  have step : (program s.pc).evalInst instructions[13]! v = w := by
    change (if v.readReg64 .x0 == 0#64 then v.setPC (v.pc+364#64) else v.advancePC) = _
    rw [if_pos (beq_iff_eq.mpr result),phase.cursor.pc,site_edge _ 13 104 364#64 (by decide)]
  have branch : Replay s.pc (continuation s) v [marked s 13] w := by
    have replay := retire_inside entry 13 phase.cursor.image phase.cursor.running phase.cursor.pc step
    change Replay s.pc (continuation s) v [.caller ⟨v.pc,none,none⟩] w at replay
    rwa [phase.cursor.pc] at replay
  have cursor : AfterCursor s 104 w := ⟨rfl,phase.cursor.running,phase.saved,phase.sp⟩
  obtain ⟨final,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry cursor
  exact ⟨v,trace,childDone,final,⟨(prologue entry).append (first.append (branch.append tail)),pc,live⟩⟩

theorem public_missing_endpoint_trace_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right) (missing : ∃ ep, udpProjection left = .ok (0#64,ep))
    {af bf : State} {ta tb : List Event} (doneA : Completed a af ta) (doneB : Completed b bf tb) : ta = tb := by
  have missingB : ∃ ep, udpProjection right = .ok (0#64,ep) := by
    obtain ⟨ep,h⟩ := missing
    exact ⟨ep,same.endpointProjection.symm.trans h⟩
  obtain ⟨_,ea,eaDone,fa,faDone⟩ := missing_endpoint_trace_witness entryA children missing
  obtain ⟨_,eb,ebDone,fb,fbDone⟩ := missing_endpoint_trace_witness entryB children missingB
  have child := (public_endpoint_trace_agrees entryA entryB children same eaDone ebDone).1
  have fixed := public_fixed_traces_agree same
  have shape : (setupEvents a ++ (([7,8,9,10,11,12].map (marked a) ++ ea.map (Event.child .endpoint)) ++
      ([marked a 13] ++ finishTrace a))) =
    (setupEvents b ++ (([7,8,9,10,11,12].map (marked b) ++ eb.map (Event.child .endpoint)) ++
      ([marked b 13] ++ finishTrace b))) := by
    rw [fixed.1, fixed.2.1, child]
    congr 3
    · apply List.map_congr_left
      intro i _
      exact fixed.2.2 i
    · rw [fixed.2.2]
  have ua := (Replay.unique entryA children doneA.1 doneA.2.1 faDone.1 faDone.2.1).2
  have ub := (Replay.unique entryB children doneB.1 doneB.2.1 fbDone.1 fbDone.2.1).2
  exact ua.trans (shape.trans ub.symm)

theorem local_node_trace_witness {s : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (localNode : (view s).localId = (decodedRecord s enr).id) :
    ∃ v epTrace, Discv5.ENREndpoint.ARM64.Completed (endpointLinked s) v epTrace ∧ EndpointPhase s v enr ∧
      ∃ w eqTrace, Discv5.Requirements.ByteEqual.ARM64.Completed (equalLinked s v) w eqTrace ∧
      ∃ final, Completed s final
        (setupEvents s ++ (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
          ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++ ([19,20,21].map (marked s) ++ finishTrace s)))) := by
  obtain ⟨a,epTrace,convert,ep,_,epDone⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,_,eqDone⟩ := compare_local_bounded_recorded entry children ep nonzero
  have localId : (view s).localId = Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := localNode
  have hit : b.readReg64 .x0 ≠ 0#64 := by
    rw [self.result,self.identityStable,if_pos localId]
    decide
  obtain ⟨checking,cursor⟩ := self_test entry self
  rw [if_neg hit] at cursor
  have saved : AfterCursor s 104 (afterSelfTest s b) := ⟨cursor.pc,cursor.running,self.saved,self.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry saved
  exact ⟨a,epTrace,epDone,ep,b,eqTrace,eqDone,t,
    ⟨(prologue entry).append (convert.append (comparison.append (checking.append tail))),pc,live⟩⟩

theorem public_local_node_trace_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields a.mem (enrBase a))).1 ≠ 0#64)
    (localNode : (view a).localId = (decodedRecord a left).id)
    {af bf : State} {ta tb : List Event} (doneA : Completed a af ta) (doneB : Completed b bf tb) : ta = tb := by
  have availableB : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields b.mem (enrBase b))).1 ≠ 0#64 := by
    rw [← public_endpoint_available_agrees entryA entryB same]
    exact available
  have localB : (view b).localId = (decodedRecord b right).id := by
    rw [← same.localId,← same.nodeId]
    exact localNode
  obtain ⟨_,ea,eaDone,epA,_,qa,qaDone,fa,faDone⟩ := local_node_trace_witness entryA children available localNode
  obtain ⟨_,eb,ebDone,epB,_,qb,qbDone,fb,fbDone⟩ := local_node_trace_witness entryB children availableB localB
  have endpoint := (public_endpoint_trace_agrees entryA entryB children same eaDone ebDone).1
  have equal := public_equal_trace_agrees entryA entryB children epA epB same qaDone qbDone
  have fixed := public_fixed_traces_agree same
  have equalEventsEq : equalEvents a = equalEvents b := by simp [equalEvents,marked,same.pc,same.scratch]
  have marks (xs : List Site) : xs.map (marked a) = xs.map (marked b) := by
    apply List.map_congr_left
    intro i _
    exact fixed.2.2 i
  have shape : (setupEvents a ++ (([7,8,9,10,11,12].map (marked a) ++ ea.map (Event.child .endpoint)) ++
      ((equalEvents a ++ qa.map (Event.child .equal)) ++ ([19,20,21].map (marked a) ++ finishTrace a)))) =
    (setupEvents b ++ (([7,8,9,10,11,12].map (marked b) ++ eb.map (Event.child .endpoint)) ++
      ((equalEvents b ++ qb.map (Event.child .equal)) ++ ([19,20,21].map (marked b) ++ finishTrace b)))) := by
    rw [fixed.1, fixed.2.1, endpoint, equal, equalEventsEq, marks, marks]
  have ua := (Replay.unique entryA children doneA.1 doneA.2.1 faDone.1 faDone.2.1).2
  have ub := (Replay.unique entryB children doneB.1 doneB.2.1 fbDone.1 fbDone.2.1).2
  exact ua.trans (shape.trans ub.symm)

theorem public_route_events_agree {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (phaseA : SelfPhase a ua left) (phaseB : SelfPhase b ub right) (same : PublicEq a b left right)
    {eventsA eventsB : List Event}
    (recordedA : ∃ middle childEvents, eventsA =
      (([19,20,21,22,23,24].map (marked a)) ++ childEvents.map (Event.child .find)) ++
        ([25,26].map (marked a)) ∧
      Discv5.NodeFind.ARM64.Completed (findLinked a ua) middle childEvents)
    (recordedB : ∃ middle childEvents, eventsB =
      (([19,20,21,22,23,24].map (marked b)) ++ childEvents.map (Event.child .find)) ++
        ([25,26].map (marked b)) ∧
      Discv5.NodeFind.ARM64.Completed (findLinked b ub) middle childEvents) : eventsA = eventsB := by
  obtain ⟨_,ta,rfl,doneA⟩ := recordedA
  obtain ⟨_,tb,rfl,doneB⟩ := recordedB
  have child := (public_find_trace_agrees entryA entryB children phaseA phaseB same doneA doneB).1
  have marks (xs : List Site) : xs.map (marked a) = xs.map (marked b) := by
    apply List.map_congr_left
    intro i _
    exact (public_fixed_traces_agree same).2.2 i
  rw [child,marks,marks]

theorem stale_node_trace_witness {s : State} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (known : findIndex s enr = some i)
    (stale : enr.seq.toNat ≤ ((view s).slots i).sequence.toNat) :
    ∃ a epTrace, Discv5.ENREndpoint.ARM64.Completed (endpointLinked s) a epTrace ∧ EndpointPhase s a enr ∧
      ∃ b eqTrace, Discv5.Requirements.ByteEqual.ARM64.Completed (equalLinked s a) b eqTrace ∧ SelfPhase s b enr ∧
      ∃ routeEvents, (∃ middle childEvents, routeEvents =
        (([19,20,21,22,23,24].map (marked s)) ++ childEvents.map (Event.child .find)) ++
          ([25,26].map (marked s)) ∧
        Discv5.NodeFind.ARM64.Completed (findLinked s b) middle childEvents) ∧
      ∃ final, Completed s final
        (setupEvents s ++ (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
          ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++
            (routeEvents ++ (knownTrace s i ++ ([marked s 30] ++ finishTrace s)))))) := by
  obtain ⟨a,epTrace,convert,ep,_,epDone⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,_,eqDone⟩ := compare_local_bounded_recorded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeRecorded,_⟩ := route_bounded_recorded entry children self foreign'
  obtain ⟨compared,at30⟩ := known_cmp entry phase known
  have width : (incomingSequence enr).toNat = enr.seq.toNat := by
    unfold incomingSequence
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    exact enr.seq.toBitVec.isLt
  have test : ConditionHolds .LS (knownCmp s c enr i).pstate = true := by
    change ConditionHolds .LS (Discv5.Model.Closer.ARM64.compareFlags
      (incomingSequence enr) ((view s).slots i).sequence) = true
    rw [cmp_ls,width,decide_eq_true stale]
  obtain ⟨branch,at104⟩ := at30.conditional (j:=104) entry .LS 296#64 true rfl test (by decide)
  let v := (knownCmp s c enr i).setPC (sitePC s.pc 104)
  have saved : AfterCursor s 104 v := ⟨at104.pc,at104.running,phase.saved,phase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry saved
  exact ⟨a,epTrace,epDone,ep,b,eqTrace,eqDone,self,routeEvents,routeRecorded,t,
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append
      (compared.append (branch.append tail))))),pc,live⟩⟩

theorem public_stale_node_trace_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right) {i : Nat}
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields a.mem (enrBase a))).1 ≠ 0#64)
    (foreign : (view a).localId ≠ (decodedRecord a left).id)
    (known : findIndex a left = some i)
    (stale : left.seq.toNat ≤ ((view a).slots i).sequence.toNat)
    {af bf : State} {ta tb : List Event} (doneA : Completed a af ta) (doneB : Completed b bf tb) : ta = tb := by
  have availableB : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields b.mem (enrBase b))).1 ≠ 0#64 := by
    rw [← public_endpoint_available_agrees entryA entryB same]
    exact available
  have foreignB : (view b).localId ≠ (decodedRecord b right).id := by
    rw [← same.localId,← same.nodeId]
    exact foreign
  have knownB : findIndex b right = some i := (public_find_agrees same).symm.trans known
  have inside : i < 442 := find_in_range known
  have staleB : right.seq.toNat ≤ ((view b).slots i).sequence.toNat := by
    rw [← same.sequence,← (same.slots i inside).sequence]
    exact stale
  obtain ⟨_,ea,eaDone,epA,_,qa,qaDone,selfA,ra,raDone,fa,faDone⟩ :=
    stale_node_trace_witness entryA children available foreign known stale
  obtain ⟨_,eb,ebDone,epB,_,qb,qbDone,selfB,rb,rbDone,fb,fbDone⟩ :=
    stale_node_trace_witness entryB children availableB foreignB knownB staleB
  have endpoint := (public_endpoint_trace_agrees entryA entryB children same eaDone ebDone).1
  have equal := public_equal_trace_agrees entryA entryB children epA epB same qaDone qbDone
  have route := public_route_events_agree entryA entryB children selfA selfB same raDone rbDone
  have fixed := public_fixed_traces_agree same
  have equalEventsEq : equalEvents a = equalEvents b := by simp [equalEvents,marked,same.pc,same.scratch]
  have knownEq : knownTrace a i = knownTrace b i := by
    simp [knownTrace,marked,slotAddress,same.pc,same.tableAddress,same.enrAddress]
  have marks (xs : List Site) : xs.map (marked a) = xs.map (marked b) := by
    apply List.map_congr_left
    intro j _
    exact fixed.2.2 j
  have shape : (setupEvents a ++ (([7,8,9,10,11,12].map (marked a) ++ ea.map (Event.child .endpoint)) ++
      ((equalEvents a ++ qa.map (Event.child .equal)) ++ (ra ++ (knownTrace a i ++ ([marked a 30] ++ finishTrace a)))))) =
    (setupEvents b ++ (([7,8,9,10,11,12].map (marked b) ++ eb.map (Event.child .endpoint)) ++
      ((equalEvents b ++ qb.map (Event.child .equal)) ++ (rb ++ (knownTrace b i ++ ([marked b 30] ++ finishTrace b)))))) := by
    rw [fixed.1, fixed.2.1, endpoint, equal, equalEventsEq, route, knownEq, marks, fixed.2.2]
  have ua := (Replay.unique entryA children doneA.1 doneA.2.1 faDone.1 faDone.2.1).2
  have ub := (Replay.unique entryB children doneB.1 doneB.2.1 fbDone.1 fbDone.2.1).2
  exact ua.trans (shape.trans ub.symm)

theorem known_fit_test_trace_exact {s u : State} {i : Nat} (entry : Entry s enr) (cursor : Cursor s 36 u)
    (selected : u.readReg64 (.gpr 21) = slotAddress (view s) i)
    (value : (u.readReg64 .x0 != 0#64) = knownPermitted s i) :
    ∃ events, Replay s.pc (continuation s) u events (afterKnownTest s u i) ∧
      Cursor s (if knownPermitted s i then 83 else 104) (afterKnownTest s u i) ∧
      events = (if knownPermitted s i then [marked s 36,marked s 37,marked s 38,marked s 39]
        else [marked s 36,marked s 37,marked s 38]) ∧ events.length ≤ 4 := by
  obtain ⟨remember,at37⟩ := cursor.move (j:=37) entry 9 0 (by decide) rfl (by decide)
  let a := Discv5.Model.NodeCount.ARM64.writeAt u 9 (u.readReg64 .x0) (sitePC s.pc 37)
  have there : Cursor s 37 a := at37
  obtain ⟨selectedResult,at38⟩ := there.move (j:=38) entry 0 21 (by decide) rfl (by decide)
  have index : a.readReg64 (.gpr 21) = slotAddress (view s) i := rfl.trans selected
  rw [index] at selectedResult at38
  let b := Discv5.Model.NodeCount.ARM64.writeAt a 0 (slotAddress (view s) i) (sitePC s.pc 38)
  have here : Cursor s 38 b := at38
  obtain ⟨branched,next⟩ := Cursor.zeroBranch (yes:=104) (no:=39) entry here 9 264#64 rfl (by decide) (by decide)
  have remembered : b.readReg64 (.gpr 9) = u.readReg64 .x0 := by
    exact Discv5.Model.NodeCount.ARM64.write_same u 9 (u.readReg64 .x0) (sitePC s.pc 37) (by decide)
  rw [remembered] at branched next
  cases permitted : knownPermitted s i
  · have deny : u.readReg64 .x0=0#64 := (zero_iff_not_permitted _ _ value).2 permitted
    rw [if_pos deny] at branched next
    have stop : afterKnownTest s u i = b.setPC (sitePC s.pc 104) := by
      unfold afterKnownTest
      rw [permitted]
      rfl
    exact ⟨_,stop.symm ▸ remember.append (selectedResult.append branched),
      by simpa only [permitted,Bool.false_eq_true,if_false,stop] using next,by simp,by simp⟩
  · have allow : u.readReg64 .x0≠0#64 := by
      intro zero
      have contra := (zero_iff_not_permitted _ _ value).1 zero
      rw [permitted] at contra
      contradiction
    rw [if_neg allow] at branched next
    obtain ⟨jumped,at83⟩ := next.jump (j:=83) entry 176#64 rfl (by decide)
    have stop : afterKnownTest s u i = (b.setPC (sitePC s.pc 39)).setPC (sitePC s.pc 83) := by
      unfold afterKnownTest
      rw [permitted]
      rfl
    exact ⟨_,stop.symm ▸ remember.append (selectedResult.append (branched.append jumped)),
      by simpa only [permitted,if_true,stop] using at83,by simp,by simp⟩

theorem known_fit_route_trace_exact {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ KnownFitsPhase s t i ∧
      (∃ middle childEvents tail, events = knownFitsEvents s i ++ (childEvents.map (Event.child .fits) ++ tail) ∧
        Discv5.IPFits.ARM64.Completed (knownFitsLinked s u enr i) middle childEvents ∧
        tail = (if knownPermitted s i then [marked s 36,marked s 37,marked s 38,marked s 39]
          else [marked s 36,marked s 37,marked s 38])) ∧ events.length ≤ 90277 := by
  obtain ⟨prepared,setup⟩ := known_fits_setup entry phase known fresh
  obtain ⟨t,events,called,at36,sp,frame,value,kept,stable,bound,done⟩ :=
    fits_run_bounded_recorded (call:=35) entry children rfl (by decide) setup
  change (t.readReg64 .x0 != 0#64) = knownPermitted s i at value
  have keep (reg : BitVec 5) (lo : 19≤reg.toNat) (hi : reg.toNat≤30) := kept reg lo hi
  have selection : t.readReg64 (.gpr 21) = slotAddress (view s) i := by
    have old : u.readReg64 (.gpr 21) = slotAddress (view s) i := by
      rw [phase.selection,known]
      rfl
    exact (keep 21 (by decide) (by decide)).trans (rfl.trans old)
  obtain ⟨tail,tested,next,tailEvents,tailBound⟩ := known_fit_test_trace_exact entry at36 selection value
  refine ⟨_,_,prepared.append (called.append tested),⟨next,sp,frame,
    saved_after_find entry phase.saved frame stable,
    (endpoint_after_find entry stable).trans phase.endpoint,
    endpoint_read_after_child entry stable phase.endpointRead,?_,?_,?_,?_⟩,⟨t,events,tail,rfl,done,tailEvents⟩,?_⟩
  · exact (keep 19 (by decide) (by decide)).trans (rfl.trans phase.enrPointer)
  · exact (keep 20 (by decide) (by decide)).trans (rfl.trans phase.recordPointer)
  · exact selection
  · exact Discv5.Model.NodeCount.ARM64.write_same _ 0 (slotAddress (view s) i) (sitePC s.pc 38) (by decide)

  · simp [knownFitsEvents,knownTrace]
    omega

theorem public_known_fit_events_agree {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    {i : Nat} (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (phaseA : RoutePhase a ua left) (phaseB : RoutePhase b ub right) (same : PublicEq a b left right)
    (knownA : findIndex a left = some i) (knownB : findIndex b right = some i)
    (freshA : ((view a).slots i).sequence.toNat < left.seq.toNat)
    (freshB : ((view b).slots i).sequence.toNat < right.seq.toNat)
    {eventsA eventsB : List Event}
    (recordedA : ∃ middle childEvents tail, eventsA = knownFitsEvents a i ++ (childEvents.map (Event.child .fits) ++ tail) ∧
      Discv5.IPFits.ARM64.Completed (knownFitsLinked a ua left i) middle childEvents ∧
      tail = (if knownPermitted a i then [marked a 36,marked a 37,marked a 38,marked a 39]
        else [marked a 36,marked a 37,marked a 38]))
    (recordedB : ∃ middle childEvents tail, eventsB = knownFitsEvents b i ++ (childEvents.map (Event.child .fits) ++ tail) ∧
      Discv5.IPFits.ARM64.Completed (knownFitsLinked b ub right i) middle childEvents ∧
      tail = (if knownPermitted b i then [marked b 36,marked b 37,marked b 38,marked b 39]
        else [marked b 36,marked b 37,marked b 38])) : eventsA = eventsB := by
  obtain ⟨_,ca,_,rfl,doneA,rfl⟩ := recordedA
  obtain ⟨_,cb,_,rfl,doneB,rfl⟩ := recordedB
  have inside : i<442 := find_in_range knownA
  have args := public_known_fits_arguments_agree (ua:=ua) (ub:=ub) same inside
  have child := public_fits_trace_agrees entryA entryB children
    (known_fits_setup entryA phaseA knownA freshA).2 (known_fits_setup entryB phaseB knownB freshB).2
    same args.1 args.2 doneA doneB
  have events : knownFitsEvents a i = knownFitsEvents b i := by
    simp [knownFitsEvents,knownTrace,marked,slotAddress,same.pc,same.tableAddress,same.enrAddress]
  have marks : ∀ j, marked a j = marked b j := (public_fixed_traces_agree same).2.2
  rw [child,events,public_known_permitted_agrees same i inside]
  simp only [marks]

theorem known_denied_trace_witness {s : State} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat)
    (denied : knownPermitted s i = false) :
    ∃ a epTrace, Discv5.ENREndpoint.ARM64.Completed (endpointLinked s) a epTrace ∧ EndpointPhase s a enr ∧
      ∃ b eqTrace, Discv5.Requirements.ByteEqual.ARM64.Completed (equalLinked s a) b eqTrace ∧ SelfPhase s b enr ∧
      ∃ c routeEvents, RoutePhase s c enr ∧ (∃ middle childEvents, routeEvents =
        (([19,20,21,22,23,24].map (marked s)) ++ childEvents.map (Event.child .find)) ++
          ([25,26].map (marked s)) ∧ Discv5.NodeFind.ARM64.Completed (findLinked s b) middle childEvents) ∧
      ∃ fitEvents, (∃ middle childEvents tail, fitEvents = knownFitsEvents s i ++ (childEvents.map (Event.child .fits) ++ tail) ∧
        Discv5.IPFits.ARM64.Completed (knownFitsLinked s c enr i) middle childEvents ∧
        tail = (if knownPermitted s i then [marked s 36,marked s 37,marked s 38,marked s 39]
          else [marked s 36,marked s 37,marked s 38])) ∧
      ∃ final, Completed s final
        (setupEvents s ++ (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
          ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++ (routeEvents ++ (fitEvents ++ finishTrace s))))) := by
  obtain ⟨a,epTrace,convert,ep,_,epDone⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,_,eqDone⟩ := compare_local_bounded_recorded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeRecorded,_⟩ := route_bounded_recorded entry children self foreign'
  obtain ⟨v,fitEvents,fitTrace,fitPhase,fitRecorded,_⟩ :=
    known_fit_route_trace_exact entry children phase known fresh
  have atReturn := fitPhase.cursor
  change Cursor s (if knownPermitted s i then 83 else 104) v at atReturn
  simp only [denied,Bool.false_eq_true,if_false] at atReturn
  have saved : AfterCursor s 104 v := ⟨atReturn.pc,atReturn.running,fitPhase.saved,fitPhase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry saved
  exact ⟨a,epTrace,epDone,ep,b,eqTrace,eqDone,self,c,routeEvents,phase,routeRecorded,fitEvents,fitRecorded,t,
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append (fitTrace.append tail)))),pc,live⟩⟩

theorem public_known_denied_trace_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right) {i : Nat}
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields a.mem (enrBase a))).1 ≠ 0#64)
    (foreign : (view a).localId ≠ (decodedRecord a left).id)
    (known : findIndex a left = some i)
    (fresh : ((view a).slots i).sequence.toNat < left.seq.toNat)
    (denied : knownPermitted a i = false)
    {af bf : State} {ta tb : List Event} (doneA : Completed a af ta) (doneB : Completed b bf tb) : ta = tb := by
  have availableB : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields b.mem (enrBase b))).1 ≠ 0#64 := by
    rw [← public_endpoint_available_agrees entryA entryB same]
    exact available
  have foreignB : (view b).localId ≠ (decodedRecord b right).id := by
    rw [← same.localId,← same.nodeId]
    exact foreign
  have knownB : findIndex b right = some i := (public_find_agrees same).symm.trans known
  have inside : i < 442 := find_in_range known
  have freshB : ((view b).slots i).sequence.toNat < right.seq.toNat := by
    rw [← same.sequence,← (same.slots i inside).sequence]
    exact fresh
  have deniedB : knownPermitted b i = false := (public_known_permitted_agrees same i inside).symm.trans denied
  obtain ⟨_,ea,eaDone,epA,_,qa,qaDone,selfA,_,ra,phaseA,raDone,ia,iaDone,fa,faDone⟩ :=
    known_denied_trace_witness entryA children available foreign known fresh denied
  obtain ⟨_,eb,ebDone,epB,_,qb,qbDone,selfB,_,rb,phaseB,rbDone,ib,ibDone,fb,fbDone⟩ :=
    known_denied_trace_witness entryB children availableB foreignB knownB freshB deniedB
  have endpoint := (public_endpoint_trace_agrees entryA entryB children same eaDone ebDone).1
  have equal := public_equal_trace_agrees entryA entryB children epA epB same qaDone qbDone
  have route := public_route_events_agree entryA entryB children selfA selfB same raDone rbDone
  have fits := public_known_fit_events_agree entryA entryB children phaseA phaseB same known knownB fresh freshB iaDone ibDone
  have fixed := public_fixed_traces_agree same
  have equalEventsEq : equalEvents a = equalEvents b := by simp [equalEvents,marked,same.pc,same.scratch]
  have marks (xs : List Site) : xs.map (marked a) = xs.map (marked b) := by
    apply List.map_congr_left
    intro j _
    exact fixed.2.2 j
  have shape : (setupEvents a ++ (([7,8,9,10,11,12].map (marked a) ++ ea.map (Event.child .endpoint)) ++
      ((equalEvents a ++ qa.map (Event.child .equal)) ++ (ra ++ (ia ++ finishTrace a))))) =
    (setupEvents b ++ (([7,8,9,10,11,12].map (marked b) ++ eb.map (Event.child .endpoint)) ++
      ((equalEvents b ++ qb.map (Event.child .equal)) ++ (rb ++ (ib ++ finishTrace b))))) := by
    rw [fixed.1, fixed.2.1, endpoint, equal, equalEventsEq, route, fits, marks]
  have ua := (Replay.unique entryA children doneA.1 doneA.2.1 faDone.1 faDone.2.1).2
  have ub := (Replay.unique entryB children doneB.1 doneB.2.1 fbDone.1 fbDone.2.1).2
  exact ua.trans (shape.trans ub.symm)

theorem public_new_fit_events_agree {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (phaseA : RoutePhase a ua left) (phaseB : RoutePhase b ub right) (same : PublicEq a b left right)
    {eventsA eventsB : List Event}
    (recordedA : ∃ middle bucketEvents fitMiddle fitEvents,
      eventsA = (([.caller ⟨sitePC a.pc 40,some (scratchBase a+8#64,8),none⟩,marked a 41,marked a 42] ++
        bucketEvents.map (Event.child .bucket)) ++ [43,44,45,46,47,48].map (marked a)) ++
        (fitEvents.map (Event.child .fits) ++ [marked a 49]) ∧
      Discv5.Bucket.ARM64.Completed (bucketLinked a ua) middle bucketEvents ∧
      FitsSetup a (newFitsLinked a middle left) left 49 ∧
      Discv5.IPFits.ARM64.Completed (newFitsLinked a middle left) fitMiddle fitEvents)
    (recordedB : ∃ middle bucketEvents fitMiddle fitEvents,
      eventsB = (([.caller ⟨sitePC b.pc 40,some (scratchBase b+8#64,8),none⟩,marked b 41,marked b 42] ++
        bucketEvents.map (Event.child .bucket)) ++ [43,44,45,46,47,48].map (marked b)) ++
        (fitEvents.map (Event.child .fits) ++ [marked b 49]) ∧
      Discv5.Bucket.ARM64.Completed (bucketLinked b ub) middle bucketEvents ∧
      FitsSetup b (newFitsLinked b middle right) right 49 ∧
      Discv5.IPFits.ARM64.Completed (newFitsLinked b middle right) fitMiddle fitEvents) : eventsA = eventsB := by
  obtain ⟨ma,ba,_,ia,rfl,baDone,setupA,iaDone⟩ := recordedA
  obtain ⟨mb,bb,_,ib,rfl,bbDone,setupB,ibDone⟩ := recordedB
  have bucket := public_bucket_trace_agrees entryA entryB children phaseA phaseB same baDone bbDone
  have args := public_new_fits_arguments_agree (ua:=ma) (ub:=mb) same
  have fits := public_fits_trace_agrees entryA entryB children setupA setupB same args.1 args.2 iaDone ibDone
  have marks (xs : List Site) : xs.map (marked a) = xs.map (marked b) := by
    apply List.map_congr_left
    intro i _
    exact (public_fixed_traces_agree same).2.2 i
  rw [bucket,fits,marks]
  simp only [marked,same.pc,same.scratch]

theorem new_denied_trace_witness {s : State}
    (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (new : findIndex s enr = none)
    (denied : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = false) :
    ∃ a epTrace, Discv5.ENREndpoint.ARM64.Completed (endpointLinked s) a epTrace ∧ EndpointPhase s a enr ∧
      ∃ b eqTrace, Discv5.Requirements.ByteEqual.ARM64.Completed (equalLinked s a) b eqTrace ∧ SelfPhase s b enr ∧
      ∃ c routeEvents, RoutePhase s c enr ∧ (∃ middle childEvents, routeEvents =
        (([19,20,21,22,23,24].map (marked s)) ++ childEvents.map (Event.child .find)) ++
          ([25,26].map (marked s)) ∧ Discv5.NodeFind.ARM64.Completed (findLinked s b) middle childEvents) ∧
      ∃ fitEvents, (∃ middle bucketEvents fitMiddle fitTrace,
        fitEvents = (([.caller ⟨sitePC s.pc 40,some (scratchBase s+8#64,8),none⟩,marked s 41,marked s 42] ++
          bucketEvents.map (Event.child .bucket)) ++ [43,44,45,46,47,48].map (marked s)) ++
          (fitTrace.map (Event.child .fits) ++ [marked s 49]) ∧
        Discv5.Bucket.ARM64.Completed (bucketLinked s c) middle bucketEvents ∧
        FitsSetup s (newFitsLinked s middle enr) enr 49 ∧
        Discv5.IPFits.ARM64.Completed (newFitsLinked s middle enr) fitMiddle fitTrace) ∧
      ∃ final, Completed s final
        (setupEvents s ++ (([7,8,9,10,11,12].map (marked s) ++ epTrace.map (Event.child .endpoint)) ++
          ((equalEvents s ++ eqTrace.map (Event.child .equal)) ++ (routeEvents ++ (fitEvents ++ finishTrace s))))) := by
  obtain ⟨a,epTrace,convert,ep,_,epDone⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,_,eqDone⟩ := compare_local_bounded_recorded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,routeRecorded,_⟩ := route_bounded_recorded entry children self foreign'
  obtain ⟨v,fitEvents,fitTrace,fitPhase,fitRecorded,_⟩ :=
    new_fit_route_bounded_recorded entry children phase new
  have atReturn := fitPhase.cursor
  simp only [denied,Bool.false_eq_true,if_false] at atReturn
  have saved : AfterCursor s 104 v := ⟨atReturn.pc,atReturn.running,fitPhase.saved,fitPhase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,thread,symbols⟩ := finish entry saved
  exact ⟨a,epTrace,epDone,ep,b,eqTrace,eqDone,self,c,routeEvents,phase,routeRecorded,fitEvents,fitRecorded,t,
    ⟨(prologue entry).append (convert.append (comparison.append (routing.append (fitTrace.append tail)))),pc,live⟩⟩

theorem public_new_denied_trace_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields a.mem (enrBase a))).1 ≠ 0#64)
    (foreign : (view a).localId ≠ (decodedRecord a left).id)
    (new : findIndex a left = none)
    (denied : fits (view a) (expectedEndpoint a) (selectedBucket a left) 0 = false)
    {af bf : State} {ta tb : List Event} (doneA : Completed a af ta) (doneB : Completed b bf tb) : ta = tb := by
  have availableB : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields b.mem (enrBase b))).1 ≠ 0#64 := by
    rw [← public_endpoint_available_agrees entryA entryB same]
    exact available
  have foreignB : (view b).localId ≠ (decodedRecord b right).id := by
    rw [← same.localId,← same.nodeId]
    exact foreign
  have newB : findIndex b right = none := (public_find_agrees same).symm.trans new
  have deniedB : fits (view b) (expectedEndpoint b) (selectedBucket b right) 0 = false := by
    rw [← public_bucket_agrees same,← public_fits_agree same]
    exact denied
  obtain ⟨_,ea,eaDone,epA,_,qa,qaDone,selfA,_,ra,phaseA,raDone,ia,iaDone,fa,faDone⟩ :=
    new_denied_trace_witness entryA children available foreign new denied
  obtain ⟨_,eb,ebDone,epB,_,qb,qbDone,selfB,_,rb,phaseB,rbDone,ib,ibDone,fb,fbDone⟩ :=
    new_denied_trace_witness entryB children availableB foreignB newB deniedB
  have endpoint := (public_endpoint_trace_agrees entryA entryB children same eaDone ebDone).1
  have equal := public_equal_trace_agrees entryA entryB children epA epB same qaDone qbDone
  have route := public_route_events_agree entryA entryB children selfA selfB same raDone rbDone
  have fits := public_new_fit_events_agree entryA entryB children phaseA phaseB same iaDone ibDone
  have fixed := public_fixed_traces_agree same
  have equalEventsEq : equalEvents a = equalEvents b := by simp [equalEvents,marked,same.pc,same.scratch]
  have marks (xs : List Site) : xs.map (marked a) = xs.map (marked b) := by
    apply List.map_congr_left
    intro j _
    exact fixed.2.2 j
  have shape : (setupEvents a ++ (([7,8,9,10,11,12].map (marked a) ++ ea.map (Event.child .endpoint)) ++
      ((equalEvents a ++ qa.map (Event.child .equal)) ++ (ra ++ (ia ++ finishTrace a))))) =
    (setupEvents b ++ (([7,8,9,10,11,12].map (marked b) ++ eb.map (Event.child .endpoint)) ++
      ((equalEvents b ++ qb.map (Event.child .equal)) ++ (rb ++ (ib ++ finishTrace b))))) := by
    rw [fixed.1, fixed.2.1, endpoint, equal, equalEventsEq, route, fits, marks]
  have ua := (Replay.unique entryA children doneA.1 doneA.2.1 faDone.1 faDone.2.1).2
  have ub := (Replay.unique entryB children doneB.1 doneB.2.1 fbDone.1 fbDone.2.1).2
  exact ua.trans (shape.trans ub.symm)

/-- Equal complete architectural traces induce equal replay prefixes at any
common event count, including prefixes before the caller's return. -/
theorem public_replay_prefix_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    {af bf ua ub : State} {wholeA wholeB headA headB : List Event}
    (doneA : Completed a af wholeA) (doneB : Completed b bf wholeB)
    (sameTrace : wholeA = wholeB)
    (prefixA : Replay a.pc (continuation a) a headA ua)
    (prefixB : Replay b.pc (continuation b) b headB ub)
    (sameLength : headA.length = headB.length) : headA = headB := by
  obtain ⟨tailA,eqA,_⟩ := doneA.1.prefix entryA children doneA.2.1 prefixA
  obtain ⟨tailB,eqB,_⟩ := doneB.1.prefix entryB children doneB.2.1 prefixB
  have equal := eqA.symm.trans (sameTrace.trans eqB)
  have taken := congrArg (List.take headA.length) equal
  have ta : List.take headA.length (headA ++ tailA) = headA := by simp
  have tb : List.take headA.length (headB ++ tailB) = headB := by rw [sameLength]; simp
  exact ta.symm.trans (taken.trans tb)

theorem member_free_trace_exact {s u : State} {bucket : Address} (entry : Entry s enr)
    (phase : CountPhase s u 54 bucket 1) (openSlot : (countView s bucket 1).count<16) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ Selected s t bucket ∧
      events = [54,55,56,57,58].map (marked s) ∧ events.length ≤ 5 := by
  obtain ⟨tested,at56⟩ := count_members_test entry phase
  have carry : ConditionHolds .CS (afterMembersCmp s u).pstate = false := by
    change (compareFlags (u.readReg64 .x0) 16#64).c = false
    rw [compare_carry,phase.count,expected_count_nat]
    exact decide_eq_false (by change ¬16≤(countView s bucket 1).count; omega)
  obtain ⟨guard,at57⟩ := at56.conditional (j:=57) entry .CS 12#64 false rfl carry (by decide)
  obtain ⟨marker,at58⟩ := at57.literalByte (j:=58) entry 23 1 (by decide) rfl (by decide)
  obtain ⟨jump,at68⟩ := at58.jump (j:=68) entry 40#64 rfl (by decide)
  refine ⟨_,_,tested.append (guard.append (marker.append jump)),⟨at68,phase.sp,phase.frame,
    phase.saved,phase.endpoint,phase.endpointRead,?_,?_,?_,?_,?_,?_⟩,rfl,?_⟩
  · exact phase.header
  · exact phase.remote
  · exact phase.record
  · exact phase.bucketReg
  · rw [chosenKind,if_pos openSlot]
    exact write_same _ 23 _ (sitePC s.pc 58) (by decide)
  · rw [chosenSlot,if_pos openSlot]
    exact (write_same u 21 (u.readReg64 .x1) (sitePC s.pc 55) (by decide)).trans phase.free

  · simp

theorem select_replacement_trace_exact {s u : State} {bucket : Address} (entry : Entry s enr)
    (phase : CountPhase s u 63 bucket 2) (saturated : 16≤(countView s bucket 1).count) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ Selected s t bucket ∧
      events = (if (countView s bucket 2).count<10 then [63,64,65,67].map (marked s) else [63,64,65,66,67].map (marked s)) ∧ events.length ≤ 5 := by
  obtain ⟨moved,at64⟩ := phase.cursor.move (j:=64) entry 21 1 (by decide) rfl (by decide)
  let a := writeAt u 21 (u.readReg64 .x1) (sitePC s.pc 64)
  have next : Cursor s 64 a := at64
  obtain ⟨tested,at65⟩ := next.compareImm (j:=65) entry 0 10 rfl (by decide)
  have guardAt : Cursor s 65 (afterReplacementCmp s u) := at65
  have flags : ConditionHolds .CC (afterReplacementCmp s u).pstate = !decide (10≤(countView s bucket 2).count) := by
    change (!(compareFlags (u.readReg64 .x0) 10#64).c) = _
    rw [compare_carry,phase.count,expected_count_nat]
    rfl
  have kind : chosenKind s bucket = 2 := if_neg (by omega)
  by_cases free : (countView s bucket 2).count<10
  · have branch : ConditionHolds .CC (afterReplacementCmp s u).pstate = true := by
      rw [flags,decide_eq_false (by omega : ¬10≤(countView s bucket 2).count)]
      rfl
    obtain ⟨guard,at67⟩ := guardAt.conditional (j:=67) entry .CC 8#64 true rfl branch (by decide)
    obtain ⟨markedEnd,at68⟩ := at67.literalByte (j:=68) entry 23 2 (by decide) rfl (by decide)
    refine ⟨_,_,moved.append (tested.append (guard.append markedEnd)),⟨at68,phase.sp,phase.frame,
      phase.saved,phase.endpoint,phase.endpointRead,phase.header,phase.remote,phase.record,
      phase.bucketReg,?_,?_⟩,by rw [if_pos free]; rfl,?_⟩
    · rw [kind]
      exact write_same _ 23 _ (sitePC s.pc 68) (by decide)
    · unfold chosenSlot
      rw [if_neg (by omega : ¬(countView s bucket 1).count<16),if_pos free]
      exact (write_same u 21 (u.readReg64 .x1) (sitePC s.pc 64) (by decide)).trans phase.free
    · simp
  · have branch : ConditionHolds .CC (afterReplacementCmp s u).pstate = false := by
      rw [flags,decide_eq_true (by omega : 10≤(countView s bucket 2).count)]
      rfl
    obtain ⟨guard,at66⟩ := guardAt.conditional (j:=66) entry .CC 8#64 false rfl branch (by decide)
    obtain ⟨oldest,at67⟩ := at66.move (j:=67) entry 21 2 (by decide) rfl (by decide)
    obtain ⟨markedEnd,at68⟩ := at67.literalByte (j:=68) entry 23 2 (by decide) rfl (by decide)
    refine ⟨_,_,moved.append (tested.append (guard.append (oldest.append markedEnd))),⟨at68,phase.sp,phase.frame,
      phase.saved,phase.endpoint,phase.endpointRead,phase.header,phase.remote,phase.record,
      phase.bucketReg,?_,?_⟩,by rw [if_neg free]; rfl,?_⟩
    · rw [kind]
      exact write_same _ 23 _ (sitePC s.pc 68) (by decide)
    · unfold chosenSlot
      rw [if_neg (by omega : ¬(countView s bucket 1).count<16),if_neg free]
      exact (write_same ((afterReplacementCmp s u).setPC (sitePC s.pc 66)) 21
        (u.readReg64 .x2) (sitePC s.pc 67) (by decide)).trans phase.oldest
    · simp

theorem public_selection_execution {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (phaseA : NewFitsPhase a ua left) (phaseB : NewFitsPhase b ub right) (same : PublicEq a b left right)
    (allowA : fits (view a) (expectedEndpoint a) (selectedBucket a left) 0 = true)
    (allowB : fits (view b) (expectedEndpoint b) (selectedBucket b right) 0 = true) :
    ∃ va vb events, Replay a.pc (continuation a) ua events va ∧
      Replay b.pc (continuation b) ub events vb ∧
      Selected a va (selectedBucket a left) ∧ Selected b vb (selectedBucket b right) := by
  obtain ⟨ma,headA,runA,countA,⟨traceA,headEqA,setupA,doneA⟩,_⟩ :=
    count_members_bounded_recorded entryA children phaseA allowA
  obtain ⟨mb,headB,runB,countB,⟨traceB,headEqB,setupB,doneB⟩,_⟩ :=
    count_members_bounded_recorded entryB children phaseB allowB
  have args := public_count_linked_arguments_agree (ua:=ua) (ub:=ub) same 50 1
  have first := public_count_trace_agrees entryA entryB children setupA setupB same args.1 args.2 doneA doneB
  have marks (xs : List Site) : xs.map (marked a) = xs.map (marked b) := by
    apply List.map_congr_left
    intro i _
    exact (public_fixed_traces_agree same).2.2 i
  have heads : headA = headB := by rw [headEqA,headEqB,first,marks]
  have bucket := public_bucket_agrees same
  have count1 : countView a (selectedBucket a left) 1 = countView b (selectedBucket b right) 1 := by
    rw [bucket]
    exact public_counts_agree same _ _
  have count2 : countView a (selectedBucket a left) 2 = countView b (selectedBucket b right) 2 := by
    rw [bucket]
    exact public_counts_agree same _ _
  by_cases free : (countView a (selectedBucket a left) 1).count<16
  · have freeB : (countView b (selectedBucket b right) 1).count<16 := by rw [← count1]; exact free
    obtain ⟨va,tailA,ra,sa,eqA,_⟩ := member_free_trace_exact entryA countA free
    obtain ⟨vb,tailB,rb,sb,eqB,_⟩ := member_free_trace_exact entryB countB freeB
    have tails : tailA = tailB := by rw [eqA,eqB,marks]
    exact ⟨va,vb,headA ++ tailA,runA.append ra,(heads.symm ▸ tails.symm ▸ runB.append rb),sa,sb⟩
  · have saturated : 16≤(countView a (selectedBucket a left) 1).count := by omega
    have saturatedB : 16≤(countView b (selectedBucket b right) 1).count := by rw [← count1]; exact saturated
    obtain ⟨na,extraA,ra,nextA,⟨traceA,eqA,setupA,doneA⟩,_⟩ :=
      count_replacements_bounded_recorded entryA children countA saturated
    obtain ⟨nb,extraB,rb,nextB,⟨traceB,eqB,setupB,doneB⟩,_⟩ :=
      count_replacements_bounded_recorded entryB children countB saturatedB
    have args := public_count_linked_arguments_agree
      (ua:=(afterMembersCmp a ma).setPC (sitePC a.pc 59))
      (ub:=(afterMembersCmp b mb).setPC (sitePC b.pc 59)) same 59 2
    have second := public_count_trace_agrees entryA entryB children setupA setupB same args.1 args.2 doneA doneB
    have extras : extraA = extraB := by rw [eqA,eqB,second,marks]
    obtain ⟨va,tailA,ra2,sa,eqA,_⟩ := select_replacement_trace_exact entryA nextA saturated
    obtain ⟨vb,tailB,rb2,sb,eqB,_⟩ := select_replacement_trace_exact entryB nextB saturatedB
    have tails : tailA = tailB := by
      rw [eqA,eqB,count2]
      split <;> apply marks
    exact ⟨va,vb,headA ++ (extraA ++ tailA),runA.append (ra.append ra2),
      (heads.symm ▸ extras.symm ▸ tails.symm ▸ runB.append (rb.append rb2)),sa,sb⟩

theorem public_new_phase_execution {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right)
    (availableA : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields a.mem (enrBase a))).1 ≠ 0#64)
    (foreignA : (view a).localId ≠ (decodedRecord a left).id) (newA : findIndex a left = none) :
    ∃ va vb events, Replay a.pc (continuation a) a events va ∧ Replay b.pc (continuation b) b events vb ∧
      NewFitsPhase a va left ∧ NewFitsPhase b vb right := by
  have availableB : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields b.mem (enrBase b))).1 ≠ 0#64 := by
    rw [← public_endpoint_available_agrees entryA entryB same]; exact availableA
  have foreignB : (view b).localId ≠ (decodedRecord b right).id := by
    rw [← same.localId,← same.nodeId]; exact foreignA
  have newB : findIndex b right = none := (public_find_agrees same).symm.trans newA
  obtain ⟨aa,ea,runEA,epA,_,doneEA⟩ := convert_endpoint_bounded_recorded entryA children
  obtain ⟨ab,eb,runEB,epB,_,doneEB⟩ := convert_endpoint_bounded_recorded entryB children
  have endpoint := (public_endpoint_trace_agrees entryA entryB children same doneEA doneEB).1
  obtain ⟨ip4,ip6,udp4,udp6,layoutA⟩ := entryA.endpointFields
  obtain ⟨ip4,ip6,udp4,udp6,layoutB⟩ := entryB.endpointFields
  have valueA : aa.readReg64 .x0 = (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields a.mem (enrBase a))).1 :=
    congrArg Prod.fst (Except.ok.inj (epA.typed.symm.trans (udp_projection_eq layoutA)))
  have valueB : ab.readReg64 .x0 = (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields b.mem (enrBase b))).1 :=
    congrArg Prod.fst (Except.ok.inj (epB.typed.symm.trans (udp_projection_eq layoutB)))
  obtain ⟨ba,qa,runQA,selfA,_,doneQA⟩ := compare_local_bounded_recorded entryA children epA (valueA.symm ▸ availableA)
  obtain ⟨bb,qb,runQB,selfB,_,doneQB⟩ := compare_local_bounded_recorded entryB children epB (valueB.symm ▸ availableB)
  have equal := public_equal_trace_agrees entryA entryB children epA epB same doneQA doneQB
  obtain ⟨ca,ra,runRA,routeA,recA,_⟩ := route_bounded_recorded entryA children selfA foreignA
  obtain ⟨cb,rb,runRB,routeB,recB,_⟩ := route_bounded_recorded entryB children selfB foreignB
  have route := public_route_events_agree entryA entryB children selfA selfB same recA recB
  obtain ⟨va,ia,runIA,fitA,irecA,_⟩ := new_fit_route_bounded_recorded entryA children routeA newA
  obtain ⟨vb,ib,runIB,fitB,irecB,_⟩ := new_fit_route_bounded_recorded entryB children routeB newB
  have fit := public_new_fit_events_agree entryA entryB children routeA routeB same irecA irecB
  have fixed := public_fixed_traces_agree same
  have equalEventsEq : equalEvents a = equalEvents b := by simp [equalEvents,marked,same.pc,same.scratch]
  have marks (xs : List Site) : xs.map (marked a) = xs.map (marked b) := by
    apply List.map_congr_left; intro i _; exact fixed.2.2 i
  let events := setupEvents a ++ (([7,8,9,10,11,12].map (marked a) ++ ea.map (Event.child .endpoint)) ++
    ((equalEvents a ++ qa.map (Event.child .equal)) ++ (ra ++ ia)))
  have eventsEq : events = setupEvents b ++ (([7,8,9,10,11,12].map (marked b) ++ eb.map (Event.child .endpoint)) ++
    ((equalEvents b ++ qb.map (Event.child .equal)) ++ (rb ++ ib))) := by
    dsimp [events]
    rw [fixed.1,endpoint,equal,equalEventsEq,route,fit]
    simp only [fixed.2.2]
  refine ⟨va,vb,events,?_,?_,fitA,fitB⟩
  · exact (prologue entryA).append (runEA.append (runQA.append (runRA.append runIA)))
  · rw [eventsEq]
    exact (prologue entryB).append (runEB.append (runQB.append (runRB.append runIB)))

theorem public_no_slot_trace_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields a.mem (enrBase a))).1 ≠ 0#64)
    (foreign : (view a).localId ≠ (decodedRecord a left).id) (new : findIndex a left = none)
    (allowed : fits (view a) (expectedEndpoint a) (selectedBucket a left) 0 = true)
    (absent : chosenSlot a (selectedBucket a left) = none)
    {af bf : State} {ta tb : List Event} (doneA : Completed a af ta) (doneB : Completed b bf tb) : ta = tb := by
  have bucket := public_bucket_agrees same
  have allowB : fits (view b) (expectedEndpoint b) (selectedBucket b right) 0 = true := by
    rw [← bucket,← public_fits_agree same]; exact allowed
  have absentB : chosenSlot b (selectedBucket b right) = none := by
    rw [← bucket,← (public_selection_agrees same _).2]; exact absent
  obtain ⟨va,vb,head,runA,runB,phaseA,phaseB⟩ := public_new_phase_execution entryA entryB children same available foreign new
  obtain ⟨wa,wb,selection,selectA,selectB,selectedA,selectedB⟩ :=
    public_selection_execution entryA entryB children phaseA phaseB same allowed allowB
  obtain ⟨testA,atA⟩ := select_test entryA selectedA
  obtain ⟨testB,atB⟩ := select_test entryB selectedB
  rw [if_pos absent] at testA atA
  rw [if_pos absentB] at testB atB
  let readyA := (writeAt wa 0 0#64 (sitePC a.pc 69)).setPC (sitePC a.pc 104)
  let readyB := (writeAt wb 0 0#64 (sitePC b.pc 69)).setPC (sitePC b.pc 104)
  have savedA : AfterCursor a 104 readyA := ⟨atA.pc,atA.running,selectedA.saved,selectedA.sp⟩
  have savedB : AfterCursor b 104 readyB := ⟨atB.pc,atB.running,selectedB.saved,selectedB.sp⟩
  obtain ⟨fa,tailA,pcA,_,liveA,_,_,_,_,_⟩ := finish entryA savedA
  obtain ⟨fb,tailB,pcB,_,liveB,_,_,_,_,_⟩ := finish entryB savedB
  have marks : [68,69].map (marked a) = [68,69].map (marked b) := by
    apply List.map_congr_left; intro i _; exact (public_fixed_traces_agree same).2.2 i
  have finishEq := (public_fixed_traces_agree same).2.1
  have actualA : Replay a.pc (continuation a) a (head ++ (selection ++ ([68,69].map (marked a) ++ finishTrace a))) fa :=
    runA.append (selectA.append (testA.append tailA))
  have actualB : Replay b.pc (continuation b) b (head ++ (selection ++ ([68,69].map (marked a) ++ finishTrace a))) fb := by
    rw [marks,finishEq]
    exact runB.append (selectB.append (testB.append tailB))
  have eqA := (Replay.unique entryA children doneA.1 doneA.2.1 actualA pcA).2
  have eqB := (Replay.unique entryB children doneB.1 doneB.2.1 actualB pcB).2
  exact eqA.trans eqB.symm

theorem copy_identifier_trace_witness {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 83 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 87 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i) (Discv5.Copy.ARM64.readBytes u.mem (enrBase s) 32) ∧ CommitEvents s events ∧ events.length ≤ 168 ∧
      ∃ v trace, events = [83,84,85,86].map (marked s) ++ trace.map (Event.child .copy) ∧
        CopySetup s v i 0 (piece (enrInput s) 0 32) 87 ∧ Discv5.Copy.ARM64.Completed v t trace := by
  obtain ⟨dest,at84⟩ := phase.cursor.move (j:=84) entry 0 21 (by decide) rfl (by decide)
  rw [phase.chosen] at dest at84
  let a := writeAt u 0 (slotAddress (view s) i) (sitePC s.pc 84)
  have next : Cursor s 84 a := at84
  obtain ⟨src,at85⟩ := next.move (j:=85) entry 1 19 (by decide) rfl (by decide)
  have source : a.readReg64 (.gpr 19)=enrBase s := rfl.trans phase.remote
  rw [source] at src at85
  obtain ⟨len,at86⟩ := at85.literal (j:=86) entry 2 32 (by decide) rfl (by decide)
  let b := writeAt a 1 (enrBase s) (sitePC s.pc 85)
  let c := writeAt b 2 32#64 (sitePC s.pc 86)
  let v := linked s c 86 (childPC s.pc .copy)
  have target := (call_destination s.pc (i:=86) (callee:=.copy) (delta:=-9112#64) (by decide)).2.2
  have invoke := at86.link entry (-9112#64) _ rfl target
  have loan : CopyLoan s i v.mem (piece (enrInput s) 0 32) :=
    phase.frame.copyInput entry fit (by simp [readRegions]) (enr_not_stack s)
      (by simp) (by change 32≤128; decide) (by change 0<128; decide)
  have ready : CopySetup s v i 0 (piece (enrInput s) 0 32) 87 :=
    ⟨rfl,site_edge _ 86 87 4#64 (by decide),phase.sp,phase.cursor.running,
      (BitVec.add_zero _).symm,by change enrBase s=enrBase s+0#64; rw [BitVec.add_zero],rfl,phase.frame,loan⟩
  obtain ⟨t,events,copy,next,mem,cap,done⟩ := advance_copy_bounded_recorded (call:=86) entry children phase fit
    (by change 0+32≤448; decide) (by decide) rfl (by decide) ready
    ⟨rfl,rfl.trans phase.remote,rfl.trans phase.record,rfl.trans phase.chosen⟩
  have loaned : CommitEvents s ([83,84,85,86].map (marked s) ++ events.map (Event.child .copy)) :=
    .append (.marked _) (.copy fit (by change 0+32≤448; decide) (by decide) ready (Or.inl rfl) done)
  refine ⟨t,_,dest.append (src.append (len.append (invoke.append copy))),next,?_,loaned,?_,⟨v,events,rfl,ready,done⟩⟩
  · change t.mem = u.mem.writeBytes _ _ at mem
    simpa only [piece,enrInput,BitVec.add_zero] using mem
  · change events.length ≤ 164 at cap
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega

theorem copy_public_key_trace_witness {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 87 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 91 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+32#64)
        (Discv5.Copy.ARM64.readBytes u.mem (enrBase s+32#64) 33) ∧ CommitEvents s events ∧ events.length ≤ 173 ∧
      ∃ v trace, events = [87,88,89,90].map (marked s) ++ trace.map (Event.child .copy) ∧
        CopySetup s v i 32 (piece (enrInput s) 32 33) 91 ∧ Discv5.Copy.ARM64.Completed v t trace := by
  obtain ⟨dest,at88⟩ := phase.cursor.add (j:=88) entry 0 (.gpr 21) 32 rfl (by decide)
  rw [phase.chosen] at dest at88
  let a := writeAt u 0 (slotAddress (view s) i+32#64) (sitePC s.pc 88)
  have next : Cursor s 88 a := at88
  obtain ⟨src,at89⟩ := next.add (j:=89) entry 1 (.gpr 19) 32 rfl (by decide)
  have source : a.readReg64 (.gpr 19)=enrBase s := rfl.trans phase.remote
  rw [source] at src at89
  obtain ⟨len,at90⟩ := at89.literal (j:=90) entry 2 33 (by decide) rfl (by decide)
  let b := writeAt a 1 (enrBase s+32#64) (sitePC s.pc 89)
  let c := writeAt b 2 33#64 (sitePC s.pc 90)
  let v := linked s c 90 (childPC s.pc .copy)
  have target := (call_destination s.pc (i:=90) (callee:=.copy) (delta:=-9128#64) (by decide)).2.2
  have invoke := at90.link entry (-9128#64) _ rfl target
  have loan : CopyLoan s i v.mem (piece (enrInput s) 32 33) :=
    phase.frame.copyInput entry fit (by simp [readRegions]) (enr_not_stack s)
      (by simp) (by change 32+33≤128; decide) (by change 32<128; decide)
  have ready : CopySetup s v i 32 (piece (enrInput s) 32 33) 91 :=
    ⟨rfl,site_edge _ 90 91 4#64 (by decide),phase.sp,phase.cursor.running,rfl,rfl,rfl,phase.frame,loan⟩
  obtain ⟨t,events,copy,next,mem,cap,done⟩ := advance_copy_bounded_recorded (call:=90) entry children phase fit
    (by change 32+33≤448; decide) (by decide) rfl (by decide) ready
    ⟨rfl,rfl.trans phase.remote,rfl.trans phase.record,rfl.trans phase.chosen⟩
  have loaned : CommitEvents s ([87,88,89,90].map (marked s) ++ events.map (Event.child .copy)) :=
    .append (.marked _) (.copy fit (by change 32+33≤448; decide) (by decide) ready (Or.inr (Or.inl rfl)) done)
  refine ⟨t,_,dest.append (src.append (len.append (invoke.append copy))),next,mem,loaned,?_,⟨v,events,rfl,ready,done⟩⟩
  change events.length ≤ 169 at cap
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

theorem copy_endpoint_trace_witness {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 91 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 95 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+72#64)
        (Discv5.Copy.ARM64.readBytes u.mem (endpointBase s) 32) ∧ CommitEvents s events ∧ events.length ≤ 168 ∧
      ∃ v trace, events = [91,92,93,94].map (marked s) ++ trace.map (Event.child .copy) ∧
        CopySetup s v i 72 (endpointSpill s) 95 ∧ Discv5.Copy.ARM64.Completed v t trace := by
  obtain ⟨dest,at92⟩ := phase.cursor.add (j:=92) entry 0 (.gpr 21) 72 rfl (by decide)
  rw [phase.chosen] at dest at92
  let a := writeAt u 0 (slotAddress (view s) i+72#64) (sitePC s.pc 92)
  have next : Cursor s 92 a := at92
  obtain ⟨src,at93⟩ := next.add (j:=93) entry 1 .sp 96 rfl (by decide)
  have source : a.readReg64 .sp+(96 : BitVec 12).zeroExtend 64=endpointBase s := by
    change u.sp+96#64=privateSP s+96#64
    rw [phase.sp]
  rw [source] at src at93
  obtain ⟨len,at94⟩ := at93.literal (j:=94) entry 2 32 (by decide) rfl (by decide)
  let b := writeAt a 1 (endpointBase s) (sitePC s.pc 93)
  let c := writeAt b 2 32#64 (sitePC s.pc 94)
  let v := linked s c 94 (childPC s.pc .copy)
  have target := (call_destination s.pc (i:=94) (callee:=.copy) (delta:=-9144#64) (by decide)).2.2
  have invoke := at94.link entry (-9144#64) _ rfl target
  have loan : CopyLoan s i v.mem (endpointSpill s) := copy_spill entry fit phase.endpointRead
  have ready : CopySetup s v i 72 (endpointSpill s) 95 :=
    ⟨rfl,site_edge _ 94 95 4#64 (by decide),phase.sp,phase.cursor.running,rfl,rfl,rfl,phase.frame,loan⟩
  obtain ⟨t,events,copy,next,mem,cap,done⟩ := advance_copy_bounded_recorded (call:=94) entry children phase fit
    (by change 72+32≤448; decide) (by decide) rfl (by decide) ready
    ⟨rfl,rfl.trans phase.remote,rfl.trans phase.record,rfl.trans phase.chosen⟩
  have loaned : CommitEvents s ([91,92,93,94].map (marked s) ++ events.map (Event.child .copy)) :=
    .append (.marked _) (.copy fit (by change 72+32≤448; decide) (by decide) ready (Or.inr (Or.inr (Or.inl rfl))) done)
  refine ⟨t,_,dest.append (src.append (len.append (invoke.append copy))),next,mem,loaned,?_,⟨v,events,rfl,ready,done⟩⟩
  change events.length ≤ 164 at cap
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega

theorem public_copy_headers_execution {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    {i : Nat} (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (fit : i<442) (phaseA : CopyPhase a ua 83 i) (phaseB : CopyPhase b ub 83 i)
    (same : PublicEq a b left right) :
    ∃ va vb events, Replay a.pc (continuation a) ua events va ∧ Replay b.pc (continuation b) ub events vb ∧
      CopyPhase a va 95 i ∧ CopyPhase b vb 95 i := by
  have sources := public_copy_sources_agree same
  have marks (xs : List Site) : xs.map (marked a) = xs.map (marked b) := by
    apply List.map_congr_left; intro j _; exact (public_fixed_traces_agree same).2.2 j
  obtain ⟨a1,eA,rA,pA,_,_,_,vA,tA,hA,sA,dA⟩ := copy_identifier_trace_witness entryA children fit phaseA
  obtain ⟨b1,eB,rB,pB,_,_,_,vB,tB,hB,sB,dB⟩ := copy_identifier_trace_witness entryB children fit phaseB
  have eq1 := public_copy_trace_agrees entryA entryB children fit (by change 0+32≤448; decide)
    (by change 0+32≤448; decide) (by decide) sA sB same (congrArg Region.base sources.1) (congrArg Region.size sources.1) dA dB
  have same1 : eA = eB := by rw [hA,hB,eq1,marks]
  obtain ⟨a2,fA,qA,zA,_,_,_,vA,tA,hA,sA,dA⟩ := copy_public_key_trace_witness entryA children fit pA
  obtain ⟨b2,fB,qB,zB,_,_,_,vB,tB,hB,sB,dB⟩ := copy_public_key_trace_witness entryB children fit pB
  have eq2 := public_copy_trace_agrees entryA entryB children fit (by change 32+33≤448; decide)
    (by change 32+33≤448; decide) (by decide) sA sB same (congrArg Region.base sources.2.1) (congrArg Region.size sources.2.1) dA dB
  have same2 : fA = fB := by rw [hA,hB,eq2,marks]
  obtain ⟨a3,gA,xA,yA,_,_,_,vA,tA,hA,sA,dA⟩ := copy_endpoint_trace_witness entryA children fit zA
  obtain ⟨b3,gB,xB,yB,_,_,_,vB,tB,hB,sB,dB⟩ := copy_endpoint_trace_witness entryB children fit zB
  have eq3 := public_copy_trace_agrees entryA entryB children fit (by change 72+32≤448; decide)
    (by change 72+32≤448; decide) (by decide) sA sB same (congrArg Region.base sources.2.2.1) (congrArg Region.size sources.2.2.1) dA dB
  have same3 : gA = gB := by rw [hA,hB,eq3,marks]
  exact ⟨a3,b3,eA ++ (fA ++ gA),rA.append (qA.append xA),
    (same1.symm ▸ same2.symm ▸ same3.symm ▸ rB.append (qB.append xB)),yA,yB⟩

theorem store_record_sequence_trace_witness {s u : State} {i : Nat} (entry : Entry s enr)
    (fit : i<442) (phase : CopyPhase s u 95 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 97 i ∧
      t.mem = u.mem.write64 (slotAddress (view s) i+112#64) (incomingSequence enr) ∧ CommitEvents s events ∧ events.length ≤ 2 ∧
      events = [.caller ⟨sitePC s.pc 95,some (enrBase s+72#64,8),none⟩,
        .caller ⟨sitePC s.pc 96,none,some (slotAddress (view s) i+112#64,8)⟩] := by
  have readable : u.mem.canRead (u.readReg64 (.gpr 19)+72#64) 8 = true := by
    rw [phase.remote]
    exact phase.frame.loanRead entry fit (r:=enrInput s) (by simp [readRegions]) (enr_not_stack s)
      (by simp) 72 8 (by change 72+8≤128; decide)
  obtain ⟨read,at96⟩ := phase.cursor.load (j:=96) entry 9 19 72#64 (by decide) readable rfl (by decide)
  have value : u.mem.read64 (enrBase s+72#64) = incomingSequence enr :=
    (phase.frame.loanWord entry fit (r:=enrInput s) (by simp [readRegions]) (enr_not_stack s)
      (by simp) (off:=72) (by change 72+8≤128; decide)).trans entry.sequence
  rw [phase.remote,value] at read at96
  let v := writeAt u 9 (incomingSequence enr) (sitePC s.pc 96)
  have here : Cursor s 96 v := at96
  have selected : v.readReg64 (.gpr 21)=slotAddress (view s) i := rfl.trans phase.chosen
  have new : v.readReg64 (.gpr 9)=incomingSequence enr := write_same _ _ _ _ (by decide)
  have admitted : v.mem.canWrite (v.readReg64 (.gpr 21)+112#64) 8 = true := by
    rw [selected]
    exact phase.frame.nodeWritable entry fit (off:=112) (by decide)
  have loaded : ImageLoaded s.pc (v.mem.write64 (v.readReg64 (.gpr 21)+112#64) (v.readReg64 (.gpr 9))) := by
    rw [selected,new]
    exact (phase.frame.nodeWord entry fit (off:=112) (by decide) (incomingSequence enr)).loaded entry fit
  obtain ⟨write,at97⟩ := here.storeWord (j:=97) entry 9 21 112#64 admitted rfl (by decide) loaded
  rw [selected,new] at write at97
  have stage : CopyPhase s v 96 i :=
    ⟨here,phase.sp,phase.frame,phase.saved,phase.endpoint,phase.endpointRead,phase.remote,phase.record,phase.chosen⟩
  exact ⟨_,_,read.append write,stage.afterWord entry fit (off:=112) (by decide) _ at97,rfl,(.append (.readEnr 95 72 (by decide)) (.writeSlot 96 i 112 fit (by decide))),by simp,rfl⟩

theorem store_record_length_trace_witness {s u : State} {i : Nat} (entry : Entry s enr)
    (fit : i<442) (phase : CopyPhase s u 97 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ PayloadPhase s t i ∧
      t.mem = u.mem.write64 (slotAddress (view s) i+136#64) (recordLengthWord s) ∧ CommitEvents s events ∧ events.length ≤ 2 ∧
      events = [.caller ⟨sitePC s.pc 97,some (recordBase s+16#64,8),none⟩,
        .caller ⟨sitePC s.pc 98,none,some (slotAddress (view s) i+136#64,8)⟩] := by
  have readable : u.mem.canRead (u.readReg64 (.gpr 20)+16#64) 8 = true := by
    rw [phase.record]
    exact phase.frame.loanRead entry fit (r:=recordHeader s) (by simp [readRegions]) (header_not_stack s)
      (by simp) 16 8 (by change 16+8≤24; decide)
  obtain ⟨read,at98⟩ := phase.cursor.load (j:=98) entry 2 20 16#64 (by decide) readable rfl (by decide)
  have value : u.mem.read64 (recordBase s+16#64) = recordLengthWord s :=
    phase.frame.loanWord entry fit (r:=recordHeader s) (by simp [readRegions]) (header_not_stack s)
      (by simp) (off:=16) (by change 16+8≤24; decide)
  rw [phase.record,value] at read at98
  let v := writeAt u 2 (recordLengthWord s) (sitePC s.pc 98)
  have here : Cursor s 98 v := at98
  have selected : v.readReg64 (.gpr 21)=slotAddress (view s) i := rfl.trans phase.chosen
  have new : v.readReg64 (.gpr 2)=recordLengthWord s := write_same _ _ _ _ (by decide)
  have admitted : v.mem.canWrite (v.readReg64 (.gpr 21)+136#64) 8 = true := by
    rw [selected]
    exact phase.frame.nodeWritable entry fit (off:=136) (by decide)
  have loaded : ImageLoaded s.pc (v.mem.write64 (v.readReg64 (.gpr 21)+136#64) (v.readReg64 (.gpr 2))) := by
    rw [selected,new]
    exact (phase.frame.nodeWord entry fit (off:=136) (by decide) (recordLengthWord s)).loaded entry fit
  obtain ⟨write,at99⟩ := here.storeWord (j:=99) entry 2 21 136#64 admitted rfl (by decide) loaded
  rw [selected,new] at write at99
  have stage : CopyPhase s v 98 i :=
    ⟨here,phase.sp,phase.frame,phase.saved,phase.endpoint,phase.endpointRead,phase.remote,phase.record,phase.chosen⟩
  exact ⟨_,_,read.append write,⟨stage.afterWord entry fit (off:=136) (by decide) _ at99,new⟩,rfl,(.append (.readRecord 97 16 (by decide)) (.writeSlot 98 i 136 fit (by decide))),by simp,rfl⟩

theorem copy_payload_trace_witness {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : PayloadPhase s u i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 103 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+144#64)
        (Discv5.Copy.ARM64.readBytes u.mem (payloadBase s) (recordLength s)) ∧
      ∃ v head tail, events = head++tail ∧ Replay s.pc (continuation s) u head v ∧
        Replay s.pc (continuation s) v tail t ∧ CopySetup s v i 144 (recordPayload s) 103 ∧ CommitEvents s events ∧ events.length ≤ 1508 ∧
        ∃ trace, events = ([.caller ⟨sitePC s.pc 99,some (recordBase s+8#64,8),none⟩,
          marked s 100,marked s 101,marked s 102] ++ trace.map (Event.child .copy)) ∧
          Discv5.Copy.ARM64.Completed v t trace := by
  have sourceRead : u.mem.canRead (u.readReg64 (.gpr 20)+8#64) 8 = true := by
    rw [phase.ready.record]
    exact phase.ready.frame.loanRead entry fit (r:=recordHeader s) (by simp [readRegions]) (header_not_stack s)
      (by simp) 8 8 (by change 8+8≤24; decide)
  obtain ⟨read,at100⟩ := phase.ready.cursor.load (j:=100) entry 9 20 8#64 (by decide) sourceRead rfl (by decide)
  have value : u.mem.read64 (recordBase s+8#64) = recordOffset s :=
    phase.ready.frame.loanWord entry fit (r:=recordHeader s) (by simp [readRegions]) (header_not_stack s)
      (by simp) (off:=8) (by change 8+8≤24; decide)
  rw [phase.ready.record,value] at read at100
  let a := writeAt u 9 (recordOffset s) (sitePC s.pc 100)
  let b := writeAt a 1 (payloadBase s) (sitePC s.pc 101)
  have first : Cursor s 100 a := at100
  have calculate : (program s.pc).evalInst instructions[(100 : Site).val]! a = b := by
    change execInstWithSvc noSyscalls (Discv5.Model.MsgField.ARM64.addShift 1 20 9 0) a = b
    rw [Discv5.Model.MsgField.ARM64.eval_addShift _ _ _ _ _ (by decide) (by decide),BitVec.shiftLeft_zero]
    have base : a.readReg64 (.gpr 20) = recordBase s := rfl.trans phase.ready.record
    have off : a.readReg64 (.gpr 9) = recordOffset s := write_same _ _ _ _ (by decide)
    rw [base,off,first.pc,site_edge _ 100 101 4#64 (by decide)]
    rfl
  have ⟨added,at101⟩ := first.retire (j:=101) entry calculate rfl rfl rfl
  change Replay s.pc (continuation s) a [.caller ⟨a.pc,none,none⟩] b at added
  rw [first.pc] at added
  obtain ⟨dest,at102⟩ := at101.add (j:=102) entry 0 (.gpr 21) 144 rfl (by decide)
  have chosen : b.readReg64 (.gpr 21)=slotAddress (view s) i := rfl.trans phase.ready.chosen
  rw [chosen] at dest at102
  let c := writeAt b 0 (slotAddress (view s) i+144#64) (sitePC s.pc 102)
  let v := linked s c 102 (childPC s.pc .copy)
  have target := (call_destination s.pc (i:=102) (callee:=.copy) (delta:=-9176#64) (by decide)).2.2
  have invoke := at102.link entry (-9176#64) _ rfl target
  have loan : CopyLoan s i v.mem (recordPayload s) := by
    have basis := phase.ready.frame.copyInput entry fit (r:=recordPayload s) (by simp [readRegions])
      (payload_not_stack entry) (by simp) (off:=0) (len:=recordLength s)
      (by change 0+recordLength s≤recordLength s; omega)
      entry.recordBound.1
    have eq : piece (recordPayload s) 0 (recordLength s) = recordPayload s := by
      unfold piece recordPayload
      rw [BitVec.add_zero]
    rwa [eq] at basis
  have len : (v.readReg64 .x2).toNat = (recordPayload s).size :=
    congrArg BitVec.toNat phase.length
  have ready : CopySetup s v i 144 (recordPayload s) 103 :=
    ⟨rfl,site_edge _ 102 103 4#64 (by decide),phase.ready.sp,phase.ready.cursor.running,rfl,rfl,len,phase.ready.frame,loan⟩
  obtain ⟨t,events,copy,next,mem,cap,done⟩ := advance_copy_bounded_recorded (call:=102) entry children phase.ready fit
    (by change 144+recordLength s≤448; have := entry.recordBound.2; omega) (by decide)
    rfl (by decide) ready
    ⟨rfl,rfl.trans phase.ready.remote,rfl.trans phase.ready.record,rfl.trans phase.ready.chosen⟩
  refine ⟨t,_,read.append (added.append (dest.append (invoke.append copy))),next,mem,
    v,_,_,by simp,read.append (added.append (dest.append invoke)),copy,ready,
    (.append (.readRecord 99 8 (by decide)) (.append (.marked [100]) (.append (.marked [101])
      (.append (.marked [102]) (.copy fit (by change 144+recordLength s≤448; have := entry.recordBound.2; omega)
        (by decide) ready (Or.inr (Or.inr (Or.inr rfl))) done))))),?_,⟨events,by simp [marked],done⟩⟩
  change events.length ≤ 5 * recordLength s + 4 at cap
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  have sizeBound := entry.recordBound.2
  omega

theorem public_commit_execution {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    {i : Nat} (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (fit : i<442) (phaseA : CopyPhase a ua 83 i) (phaseB : CopyPhase b ub 83 i)
    (same : PublicEq a b left right) :
    ∃ va vb events, Replay a.pc (continuation a) ua events va ∧ Replay b.pc (continuation b) ub events vb ∧
      va.pc = continuation a ∧ vb.pc = continuation b ∧ va.status = .Running ∧ vb.status = .Running := by
  obtain ⟨ha,hb,head,runA,runB,readyA,readyB⟩ := public_copy_headers_execution entryA entryB children fit phaseA phaseB same
  obtain ⟨sa,seqA,rsa,nextA,_,_,_,eqSA⟩ := store_record_sequence_trace_witness entryA fit readyA
  obtain ⟨sb,seqB,rsb,nextB,_,_,_,eqSB⟩ := store_record_sequence_trace_witness entryB fit readyB
  have seqEq : seqA = seqB := by rw [eqSA,eqSB]; simp [same.pc,same.enrAddress,slotAddress,same.tableAddress]
  obtain ⟨la,lenA,rla,payA,_,_,_,eqLA⟩ := store_record_length_trace_witness entryA fit nextA
  obtain ⟨lb,lenB,rlb,payB,_,_,_,eqLB⟩ := store_record_length_trace_witness entryB fit nextB
  have lenEq : lenA = lenB := by rw [eqLA,eqLB]; simp [same.pc,same.recordAddress,slotAddress,same.tableAddress]
  obtain ⟨ca,pa,rpa,lastA,_,va,preA,tailA,splitA,beforeA,afterA,setupA,_,_,traceA,shapeA,doneA⟩ :=
    copy_payload_trace_witness entryA children fit payA
  obtain ⟨cb,pb,rpb,lastB,_,vb,preB,tailB,splitB,beforeB,afterB,setupB,_,_,traceB,shapeB,doneB⟩ :=
    copy_payload_trace_witness entryB children fit payB
  have source := (public_copy_sources_agree same).2.2.2
  have payload := public_copy_trace_agrees entryA entryB children fit
    (by change 144+recordLength a≤448; have := entryA.recordBound.2; omega)
    (by change 144+recordLength b≤448; have := entryB.recordBound.2; omega)
    (by decide) setupA setupB same (congrArg Region.base source) (congrArg Region.size source) doneA doneB
  have payEq : pa = pb := by
    rw [shapeA,shapeB,payload]
    simp [marked,same.pc,same.recordAddress]
  obtain ⟨moveA,atA⟩ := lastA.cursor.move (j:=104) entryA 0 21 (by decide) rfl (by decide)
  rw [lastA.chosen] at moveA atA
  obtain ⟨moveB,atB⟩ := lastB.cursor.move (j:=104) entryB 0 21 (by decide) rfl (by decide)
  rw [lastB.chosen] at moveB atB
  let wa := writeAt ca 0 (slotAddress (view a) i) (sitePC a.pc 104)
  let wb := writeAt cb 0 (slotAddress (view b) i) (sitePC b.pc 104)
  have savedA : AfterCursor a 104 wa := ⟨atA.pc,atA.running,lastA.saved,lastA.sp⟩
  have savedB : AfterCursor b 104 wb := ⟨atB.pc,atB.running,lastB.saved,lastB.sp⟩
  obtain ⟨fa,retA,pcA,_,liveA,_,_,_,_,_⟩ := finish entryA savedA
  obtain ⟨fb,retB,pcB,_,liveB,_,_,_,_,_⟩ := finish entryB savedB
  have marks := (public_fixed_traces_agree same).2.2 103
  have finishEq := (public_fixed_traces_agree same).2.1
  refine ⟨fa,fb,head ++ (seqA ++ (lenA ++ (pa ++ ([marked a 103] ++ finishTrace a)))),?_,?_,pcA,pcB,liveA,liveB⟩
  · exact runA.append (rsa.append (rla.append (rpa.append (moveA.append retA))))
  · rw [seqEq,lenEq,payEq,marks,finishEq]
    exact runB.append (rsb.append (rlb.append (rpb.append (moveB.append retB))))

theorem public_known_phase_execution {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right) {i : Nat}
    (availableA : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields a.mem (enrBase a))).1 ≠ 0#64)
    (foreignA : (view a).localId ≠ (decodedRecord a left).id) (knownA : findIndex a left = some i)
    (freshA : ((view a).slots i).sequence.toNat < left.seq.toNat) :
    ∃ va vb events, Replay a.pc (continuation a) a events va ∧ Replay b.pc (continuation b) b events vb ∧
      KnownFitsPhase a va i ∧ KnownFitsPhase b vb i := by
  have availableB : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields b.mem (enrBase b))).1 ≠ 0#64 := by
    rw [← public_endpoint_available_agrees entryA entryB same]; exact availableA
  have foreignB : (view b).localId ≠ (decodedRecord b right).id := by
    rw [← same.localId,← same.nodeId]; exact foreignA
  have knownB : findIndex b right = some i := (public_find_agrees same).symm.trans knownA
  have inside : i<442 := find_in_range knownA
  have freshB : ((view b).slots i).sequence.toNat < right.seq.toNat := by
    rw [← same.sequence,← (same.slots i inside).sequence]
    exact freshA
  obtain ⟨aa,ea,runEA,epA,_,doneEA⟩ := convert_endpoint_bounded_recorded entryA children
  obtain ⟨ab,eb,runEB,epB,_,doneEB⟩ := convert_endpoint_bounded_recorded entryB children
  have endpoint := (public_endpoint_trace_agrees entryA entryB children same doneEA doneEB).1
  obtain ⟨ip4,ip6,udp4,udp6,layoutA⟩ := entryA.endpointFields
  obtain ⟨ip4,ip6,udp4,udp6,layoutB⟩ := entryB.endpointFields
  have valueA : aa.readReg64 .x0 = (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields a.mem (enrBase a))).1 :=
    congrArg Prod.fst (Except.ok.inj (epA.typed.symm.trans (udp_projection_eq layoutA)))
  have valueB : ab.readReg64 .x0 = (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields b.mem (enrBase b))).1 :=
    congrArg Prod.fst (Except.ok.inj (epB.typed.symm.trans (udp_projection_eq layoutB)))
  obtain ⟨ba,qa,runQA,selfA,_,doneQA⟩ := compare_local_bounded_recorded entryA children epA (valueA.symm ▸ availableA)
  obtain ⟨bb,qb,runQB,selfB,_,doneQB⟩ := compare_local_bounded_recorded entryB children epB (valueB.symm ▸ availableB)
  have equal := public_equal_trace_agrees entryA entryB children epA epB same doneQA doneQB
  obtain ⟨ca,ra,runRA,routeA,recA,_⟩ := route_bounded_recorded entryA children selfA foreignA
  obtain ⟨cb,rb,runRB,routeB,recB,_⟩ := route_bounded_recorded entryB children selfB foreignB
  have route := public_route_events_agree entryA entryB children selfA selfB same recA recB
  obtain ⟨va,ia,runIA,fitA,irecA,_⟩ := known_fit_route_trace_exact entryA children routeA knownA freshA
  obtain ⟨vb,ib,runIB,fitB,irecB,_⟩ := known_fit_route_trace_exact entryB children routeB knownB freshB
  have fit := public_known_fit_events_agree entryA entryB children routeA routeB same knownA knownB freshA freshB irecA irecB
  have fixed := public_fixed_traces_agree same
  have equalEventsEq : equalEvents a = equalEvents b := by simp [equalEvents,marked,same.pc,same.scratch]
  have marks (xs : List Site) : xs.map (marked a) = xs.map (marked b) := by
    apply List.map_congr_left; intro i _; exact fixed.2.2 i
  let events := setupEvents a ++ (([7,8,9,10,11,12].map (marked a) ++ ea.map (Event.child .endpoint)) ++
    ((equalEvents a ++ qa.map (Event.child .equal)) ++ (ra ++ ia)))
  have eventsEq : events = setupEvents b ++ (([7,8,9,10,11,12].map (marked b) ++ eb.map (Event.child .endpoint)) ++
    ((equalEvents b ++ qb.map (Event.child .equal)) ++ (rb ++ ib))) := by
    dsimp [events]
    rw [fixed.1,endpoint,equal,equalEventsEq,route,fit]
    simp only [fixed.2.2]
  refine ⟨va,vb,events,?_,?_,fitA,fitB⟩
  · exact (prologue entryA).append (runEA.append (runQA.append (runRA.append runIA)))
  · rw [eventsEq]
    exact (prologue entryB).append (runEB.append (runQB.append (runRB.append runIB)))

theorem public_known_refresh_trace_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right) {i : Nat}
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields a.mem (enrBase a))).1 ≠ 0#64)
    (foreign : (view a).localId ≠ (decodedRecord a left).id) (known : findIndex a left = some i)
    (fresh : ((view a).slots i).sequence.toNat < left.seq.toNat) (allowed : knownPermitted a i = true)
    {af bf : State} {ta tb : List Event} (doneA : Completed a af ta) (doneB : Completed b bf tb) : ta = tb := by
  have fit : i<442 := find_in_range known
  have allowB : knownPermitted b i = true := (public_known_permitted_agrees same i fit).symm.trans allowed
  obtain ⟨va,vb,head,runA,runB,phaseA,phaseB⟩ :=
    public_known_phase_execution entryA entryB children same available foreign known fresh
  obtain ⟨fa,fb,tail,commitA,commitB,pcA,pcB,_,_⟩ :=
    public_commit_execution entryA entryB children fit (known_commit phaseA allowed) (known_commit phaseB allowB) same
  have eqA := (Replay.unique entryA children doneA.1 doneA.2.1 (runA.append commitA) pcA).2
  have eqB := (Replay.unique entryB children doneB.1 doneB.2.1 (runB.append commitB) pcB).2
  exact eqA.trans eqB.symm

theorem clear_slot_trace_witness {s u : State} {bucket : Address} (entry : Entry s enr) (children : CheckedChildren)
    (phase : Selected s u bucket) {i : Nat} (chosen : chosenSlot s bucket = some i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 73 i bucket ∧
      t.mem = Discv5.Zero.ARM64.fill u.mem (slotAddress (view s) i) 448 ∧ CommitEvents s events ∧ events.length ≤ 1801 ∧
      ∃ trace, events = [68,69,70,71,72].map (marked s) ++ trace.map (Event.child .zero) ∧
        Discv5.Zero.ARM64.Completed (zeroLinked s u i) t trace := by
  obtain ⟨t,events,ran,pc,live,sp,exactMem,_,stable,perms,keep,done,limit⟩ := zero_run_bounded_recorded entry children phase chosen
  have fit := chosen_in_range chosen
  have outside (a : Address) (selected : ¬(selectedRegion s i).Contains a) : t.mem.cells a=u.mem.cells a := by
    apply stable
    intro inside
    obtain ⟨j,jf,rfl⟩ := inside
    exact selected (offset_in (slot_region entry fit) jf)
  have frame := phase.frame.commit.update perms (fun a row _ => outside a row)
  have stackStable := slot_write_keeps_upper entry fit outside
  have same := endpoint_cells_agree entry stackStable
  refine ⟨t,_,ran,⟨⟨⟨frame.loaded entry fit,live,pc⟩,sp,frame,
    saved_after_commit entry frame fit phase.saved stackStable,
    (endpoint_readback same).trans phase.endpoint,
    (Discv5.ENREndpoint.ARM64.canRead_same _ _ same).trans phase.endpointRead,?_,?_,?_⟩,?_,?_,?_,?_⟩,exactMem,.append (.marked _) (.zero phase chosen done),?_,⟨events,rfl,done⟩⟩
  · exact (keep 19 (by decide) (by decide) (by decide)).trans phase.remote
  · exact (keep 20 (by decide) (by decide) (by decide)).trans phase.record
  · exact (keep 21 (by decide) (by decide) (by decide)).trans (phase.selection.trans (by rw [chosen]; rfl))
  · exact (keep 28 (by decide) (by decide) (by decide)).trans phase.header
  · exact (keep 23 (by decide) (by decide) (by decide)).trans phase.marker
  · exact (keep 22 (by decide) (by decide) (by decide)).trans phase.bucketReg
  · intro a within
    exact (outside a (refresh_apart entry fit a within)).trans
      (phase.frame.regionCells entry (by simp [readRegions]) (prefix_not_stack s) (refresh_in_header entry within))
  · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega

theorem tag_slot_trace_witness {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 73 i bucket) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 75 i bucket ∧
      t.mem = tagSlot s i bucket u.mem ∧ CommitEvents s events ∧ events.length ≤ 2 ∧ events = [.caller ⟨sitePC s.pc 73,none,some (slotAddress (view s) i+104#64,1)⟩,
        .caller ⟨sitePC s.pc 74,none,some (slotAddress (view s) i+105#64,1)⟩] := by
  have w1 : u.mem.canWrite (u.readReg64 (.gpr 21)+104#64) 1 = true := by
    rw [phase.run.chosen]
    exact phase.run.frame.nodeWritable entry fit (off:=104) (by decide)
  have l1 : ImageLoaded s.pc (u.mem.write8 (u.readReg64 (.gpr 21)+104#64) ((u.readReg64 (.gpr 23)).truncate 8)) := by
    rw [phase.run.chosen,phase.marker,chosenKind_byte]
    exact (phase.run.frame.nodeByte entry fit (off:=104) (by decide) (chosenKind s bucket)).loaded entry fit
  obtain ⟨step1,at74⟩ := phase.run.cursor.storeByte (j:=74) entry 23 21 104#64 w1 rfl (by decide) l1
  rw [phase.run.chosen,phase.marker,chosenKind_byte] at step1 at74
  let v := patchedPC u (u.mem.write8 (slotAddress (view s) i+104#64) (chosenKind s bucket)) (sitePC s.pc 74)
  have stage : CopyPhase s v 74 i := phase.run.afterByte entry fit (off:=104) (by decide) _ at74
  have w2 : v.mem.canWrite (v.readReg64 (.gpr 21)+105#64) 1 = true := by
    rw [stage.chosen]
    exact stage.frame.nodeWritable entry fit (off:=105) (by decide)
  have held : v.readReg64 (.gpr 22)=bucket := phase.bucketReg
  have l2 : ImageLoaded s.pc (v.mem.write8 (v.readReg64 (.gpr 21)+105#64) ((v.readReg64 (.gpr 22)).truncate 8)) := by
    rw [stage.chosen,held]
    exact (stage.frame.nodeByte entry fit (off:=105) (by decide) (bucket.truncate 8)).loaded entry fit
  obtain ⟨step2,at75⟩ := stage.cursor.storeByte (j:=75) entry 22 21 105#64 w2 rfl (by decide) l2
  rw [stage.chosen,held] at step2 at75
  have stable (off : Nat) (bound : off<448) (m : Memory) (byte : BitVec 8) (a : Address)
      (timer : (refreshLoan s).Contains a) :
      (m.write8 (slotAddress (view s) i+BitVec.ofNat 64 off) byte).cells a = m.cells a := by
    change (m.writeBytes (slotAddress (view s) i+BitVec.ofNat 64 off) [byte]).cells a=m.cells a
    apply Discv5.Copy.ARM64.writeBytes_outside
    intro inside
    exact refresh_apart entry fit a timer (within_piece (selectedRegion s i) (slot_region entry fit)
      (off:=off) (width:=1) (by change off+1≤448; omega) inside)
  exact ⟨_,_,step1.append step2,⟨stage.afterByte entry fit (off:=105) (by decide) _ at75,
    phase.header,phase.marker,phase.bucketReg,fun a timer =>
      (stable 105 (by decide) _ _ a timer).trans
        ((stable 104 (by decide) _ _ a timer).trans (phase.refresh a timer))⟩,rfl,.append (.writeSlotByte 73 i 104 fit (by decide)) (.writeSlotByte 74 i 105 fit (by decide)),by simp,rfl⟩

theorem stamp_slot_trace_witness {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 75 i bucket) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 78 i bucket ∧
      t.readReg64 (.gpr 9)=now s ∧ t.mem = stampSlot s i u.mem ∧ CommitEvents s events ∧ events.length ≤ 3 ∧ events = [.caller ⟨sitePC s.pc 75,some (scratchBase s+24#64,8),none⟩,
        .caller ⟨sitePC s.pc 76,none,some (slotAddress (view s) i+120#64,8)⟩,
        .caller ⟨sitePC s.pc 77,none,some (slotAddress (view s) i+128#64,8)⟩] := by
  have readable : u.mem.canRead (u.readReg64 (.gpr 28)+24#64) 8 = true := by
    rw [phase.header]
    exact phase.run.frame.loanRead entry fit (r:=scratch s) (by simp [readRegions]) (scratch_not_stack s)
      (by simp) 24 8 (by change 24+8≤32; decide)
  obtain ⟨loaded,at76⟩ := phase.run.cursor.load (j:=76) entry 9 28 24#64 (by decide) readable rfl (by decide)
  have tick : u.mem.read64 (scratchBase s+24#64) = now s :=
    phase.run.frame.loanWord entry fit (r:=scratch s) (by simp [readRegions]) (scratch_not_stack s)
      (by simp) (off:=24) (by change 24+8≤32; decide)
  rw [phase.header,tick] at loaded at76
  let t := writeAt u 9 (now s) (sitePC s.pc 76)
  have ready : InstallPhase s t 76 i bucket :=
    ⟨⟨at76,phase.run.sp,phase.run.frame,phase.run.saved,phase.run.endpoint,phase.run.endpointRead,
      phase.run.remote,phase.run.record,phase.run.chosen⟩,phase.header,phase.marker,phase.bucketReg,phase.refresh⟩
  have timestamp : t.readReg64 (.gpr 9)=now s := write_same _ _ _ _ (by decide)
  obtain ⟨wrote,at77⟩ := install_word (next:=77) entry fit (off:=120) (by decide) ready _ timestamp rfl (by decide)
  obtain ⟨finished,at78⟩ := install_word (next:=78) entry fit (off:=128) (by decide) at77 _ timestamp rfl (by decide)
  exact ⟨_,_,loaded.append (wrote.append finished),at78,timestamp,rfl,.append (.readScratch 75 24 (by decide)) (.append (.writeSlot 76 i 120 fit (by decide)) (.writeSlot 77 i 128 fit (by decide))),by simp,rfl⟩

theorem schedule_refresh_trace_witness {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 78 i bucket)
    (stamp : u.readReg64 (.gpr 9)=now s) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 83 i ∧
      t.mem=refreshedSchedule s u.mem ∧ CommitEvents s events ∧ events.length ≤ 5 ∧
      events = ([.caller ⟨sitePC s.pc 78,some (scratchBase s+8#64,8),none⟩,
        .caller ⟨sitePC s.pc 79,some (stateBase s+168#64,8),none⟩,marked s 80] ++
        if (view s).nextRefresh = 0#64 then [marked s 81,.caller ⟨sitePC s.pc 82,none,some (stateBase s+168#64,8)⟩] else []) := by
  have pointerRead : u.mem.canRead (u.readReg64 (.gpr 28)+8#64) 8 = true := by
    rw [phase.header]
    exact phase.run.frame.loanRead entry fit (r:=scratch s) (by simp [readRegions]) (scratch_not_stack s)
      (by simp) 8 8 (by change 8+8≤32; decide)
  obtain ⟨pointer,at79⟩ := phase.run.cursor.load (j:=79) entry 10 28 8#64 (by decide) pointerRead rfl (by decide)
  have baseEq : u.mem.read64 (scratchBase s+8#64) = stateBase s :=
    phase.run.frame.loanWord entry fit (r:=scratch s) (by simp [readRegions]) (scratch_not_stack s)
      (by simp) (off:=8) (by change 8+8≤32; decide)
  rw [phase.header,baseEq] at pointer at79
  let a := writeAt u 10 (stateBase s) (sitePC s.pc 79)
  have cursor : Cursor s 79 a := at79
  have baseReg : a.readReg64 (.gpr 10)=stateBase s := write_same _ _ _ _ (by decide)
  have within (j : Nat) (bound : j<8) : (refreshLoan s).Contains (stateBase s+168#64+BitVec.ofNat 64 j) :=
    offset_in (entry.writeValid (refreshLoan s) (by simp [writeRegions])) bound
  have data (j : Nat) (hf : j<8) :
      a.mem.cells (stateBase s+168#64+BitVec.ofNat 64 j) =
        s.mem.cells (stateBase s+168#64+BitVec.ofNat 64 j) := phase.refresh _ (within j hf)
  have read : a.mem.canRead (a.readReg64 (.gpr 10)+168#64) 8 = true := by
    rw [baseReg]
    exact (Discv5.ENREndpoint.ARM64.canRead_same _ _ data).trans
      (read_piece s.mem (stateHeader s) (off:=168) (by change 168+8≤2096; decide)
        (entry.readGrant _ (by simp [readRegions])))
  obtain ⟨timer,at80⟩ := cursor.load (j:=80) entry 11 10 168#64 (by decide) read rfl (by decide)
  have seen : a.mem.read64 (stateBase s+168#64) = (view s).nextRefresh :=
    Discv5.ENREndpoint.ARM64.read64_same _ data
  rw [baseReg,seen] at timer at80
  let b := writeAt a 11 (view s).nextRefresh (sitePC s.pc 80)
  have test : Cursor s 80 b := at80
  obtain ⟨branch,after⟩ := Cursor.nonzeroBranch (yes:=83) (no:=81) entry test 11 12#64 rfl (by decide) (by decide)
  have timerReg : b.readReg64 (.gpr 11) = (view s).nextRefresh := write_same _ _ _ _ (by decide)
  rw [timerReg] at branch after
  by_cases empty : (view s).nextRefresh = 0#64
  · rw [if_pos empty] at branch after
    let c := b.setPC (sitePC s.pc 81)
    have step : Cursor s 81 c := after
    obtain ⟨plus,at82⟩ := step.add (j:=82) entry 9 (.gpr 9) 1000 rfl (by decide)
    have stamped : c.readReg64 (.gpr 9)=now s := rfl.trans stamp
    rw [stamped] at plus at82
    let d := writeAt c 9 (now s+1000#64) (sitePC s.pc 82)
    have cursor : Cursor s 82 d := at82
    have storeVal : d.readReg64 (.gpr 9)=now s+1000#64 := write_same _ _ _ _ (by decide)
    have stateReg : d.readReg64 (.gpr 10)=stateBase s := rfl.trans baseReg
    have writable : d.mem.canWrite (d.readReg64 (.gpr 10)+168#64) 8 = true := by
      rw [stateReg]
      have grant := frame_canWrite phase.run.frame.perms (r:=refreshLoan s)
        (entry.writeGrant (refreshLoan s) (by simp [writeRegions])) (off:=0) (width:=8)
        (by change 0+8≤8; decide)
      change d.mem.canWrite (stateBase s+168#64+0#64) 8 = true at grant
      rwa [BitVec.add_zero] at grant
    have frame := phase.run.frame.refreshWord entry (now s+1000#64)
    have loaded : ImageLoaded s.pc (d.mem.write64 (d.readReg64 (.gpr 10)+168#64) (d.readReg64 (.gpr 9))) := by
      rw [stateReg,storeVal]
      exact frame.loaded entry fit
    obtain ⟨store,at83⟩ := cursor.storeWord (j:=83) entry 9 10 168#64 writable rfl (by decide) loaded
    rw [stateReg,storeVal] at store at83
    have stable (p : Address) (inside : (stack s).Contains p) :
        (u.mem.write64 (stateBase s+168#64) (now s+1000#64)).cells p = u.mem.cells p := by
      rw [write64_bytes]
      apply Discv5.Copy.ARM64.writeBytes_outside
      intro hit
      apply entry.stackSeparate (stateHeader s) (by simp [readRegions]) (prefix_not_stack s) p inside
      apply refresh_in_header entry
      obtain ⟨j,bound,rfl⟩ := hit
      exact within j bound
    have epCells := endpoint_cells_agree entry stable
    refine ⟨_,_,pointer.append (timer.append (branch.append (plus.append store))),⟨at83,phase.run.sp,frame,
      saved_after_commit entry frame fit phase.run.saved stable,
      (endpoint_readback epCells).trans phase.run.endpoint,
      (Discv5.ENREndpoint.ARM64.canRead_same _ _ epCells).trans phase.run.endpointRead,
      phase.run.remote,phase.run.record,phase.run.chosen⟩,?_,.append (.readScratch 78 8 (by decide)) (.append (.readState 79 168 (by decide)) (.append (.marked [80]) (.append (.marked [81]) (.writeRefresh 82)))),by simp,by rw [if_pos empty]; rfl⟩
    exact (if_pos empty).symm
  · rw [if_neg empty] at branch after
    exact ⟨_,_,pointer.append (timer.append branch),
      ⟨after,phase.run.sp,phase.run.frame,phase.run.saved,phase.run.endpoint,phase.run.endpointRead,
        phase.run.remote,phase.run.record,phase.run.chosen⟩,(if_neg empty).symm,.append (.readScratch 78 8 (by decide)) (.append (.readState 79 168 (by decide)) (.marked [80])),by simp,by rw [if_neg empty]; rfl⟩

theorem public_install_execution {a b ua ub : State} {left right : EthLib.Networking.Enr.Enr}
    {bucketA bucketB : Address} {i : Nat} (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (phaseA : Selected a ua bucketA) (phaseB : Selected b ub bucketB)
    (chosenA : chosenSlot a bucketA = some i) (chosenB : chosenSlot b bucketB = some i)
    (same : PublicEq a b left right) :
    ∃ va vb events, Replay a.pc (continuation a) ua events va ∧ Replay b.pc (continuation b) ub events vb ∧
      CopyPhase a va 83 i ∧ CopyPhase b vb 83 i := by
  have fit : i<442 := chosen_in_range chosenA
  have marks (xs : List Site) : xs.map (marked a) = xs.map (marked b) := by
    apply List.map_congr_left; intro j _; exact (public_fixed_traces_agree same).2.2 j
  obtain ⟨ca,clearA,rcA,nextA,_,_,_,traceA,eqA,doneA⟩ := clear_slot_trace_witness entryA children phaseA chosenA
  obtain ⟨cb,clearB,rcB,nextB,_,_,_,traceB,eqB,doneB⟩ := clear_slot_trace_witness entryB children phaseB chosenB
  have zero := public_zero_trace_agrees entryA entryB children phaseA phaseB same chosenA chosenB doneA doneB
  have clearEq : clearA = clearB := by rw [eqA,eqB,zero,marks]
  obtain ⟨ta,tagA,rtA,taggedA,_,_,_,tagEqA⟩ := tag_slot_trace_witness entryA fit nextA
  obtain ⟨tb,tagB,rtB,taggedB,_,_,_,tagEqB⟩ := tag_slot_trace_witness entryB fit nextB
  have tagEq : tagA = tagB := by rw [tagEqA,tagEqB]; simp [same.pc,slotAddress,same.tableAddress]
  obtain ⟨sa,stampA,rsA,stampedA,tickA,_,_,_,stampEqA⟩ := stamp_slot_trace_witness entryA fit taggedA
  obtain ⟨sb,stampB,rsB,stampedB,tickB,_,_,_,stampEqB⟩ := stamp_slot_trace_witness entryB fit taggedB
  have stampEq : stampA = stampB := by rw [stampEqA,stampEqB]; simp [same.pc,same.scratch,slotAddress,same.tableAddress]
  obtain ⟨va,refreshA,rrA,readyA,_,_,_,refreshEqA⟩ := schedule_refresh_trace_witness entryA fit stampedA tickA
  obtain ⟨vb,refreshB,rrB,readyB,_,_,_,refreshEqB⟩ := schedule_refresh_trace_witness entryB fit stampedB tickB
  have refreshEq : refreshA = refreshB := by
    rw [refreshEqA,refreshEqB,same.refresh]
    simp [marked,same.pc,same.scratch,same.stateAddress]
  exact ⟨va,vb,clearA ++ (tagA ++ (stampA ++ refreshA)),rcA.append (rtA.append (rsA.append rrA)),
    (clearEq.symm ▸ tagEq.symm ▸ stampEq.symm ▸ refreshEq.symm ▸ rcB.append (rtB.append (rsB.append rrB))),readyA,readyB⟩

theorem public_new_install_trace_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right) {i : Nat}
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields a.mem (enrBase a))).1 ≠ 0#64)
    (foreign : (view a).localId ≠ (decodedRecord a left).id) (new : findIndex a left = none)
    (allowed : fits (view a) (expectedEndpoint a) (selectedBucket a left) 0 = true)
    (chosen : chosenSlot a (selectedBucket a left) = some i)
    {af bf : State} {ta tb : List Event} (doneA : Completed a af ta) (doneB : Completed b bf tb) : ta = tb := by
  have bucket := public_bucket_agrees same
  have allowB : fits (view b) (expectedEndpoint b) (selectedBucket b right) 0 = true := by
    rw [← bucket,← public_fits_agree same]; exact allowed
  have chosenB : chosenSlot b (selectedBucket b right) = some i := by
    rw [← bucket,← (public_selection_agrees same _).2]; exact chosen
  obtain ⟨va,vb,head,runA,runB,phaseA,phaseB⟩ := public_new_phase_execution entryA entryB children same available foreign new
  obtain ⟨wa,wb,selection,selectA,selectB,selectedA,selectedB⟩ :=
    public_selection_execution entryA entryB children phaseA phaseB same allowed allowB
  obtain ⟨xa,xb,install,instA,instB,copyA,copyB⟩ :=
    public_install_execution entryA entryB children selectedA selectedB chosen chosenB same
  have fit : i<442 := chosen_in_range chosen
  obtain ⟨fa,fb,tail,commitA,commitB,pcA,pcB,_,_⟩ :=
    public_commit_execution entryA entryB children fit copyA copyB same
  have eqA := (Replay.unique entryA children doneA.1 doneA.2.1 (runA.append (selectA.append (instA.append commitA))) pcA).2
  have eqB := (Replay.unique entryB children doneB.1 doneB.2.1 (runB.append (selectB.append (instB.append commitB))) pcB).2
  exact eqA.trans eqB.symm

theorem public_completed_trace_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right)
    {af bf : State} {ta tb : List Event} (doneA : Completed a af ta) (doneB : Completed b bf tb) : ta = tb := by
  by_cases missing : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields a.mem (enrBase a))).1 = 0#64
  · obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entryA.endpointFields
    have projected := udp_projection_eq layout
    have absent : ∃ ep, udpProjection left = .ok (0#64,ep) := by
      refine ⟨(Discv5.ENREndpoint.reference
        (Discv5.ENREndpoint.ARM64.fields a.mem (enrBase a))).2,?_⟩
      rw [projected]
      exact congrArg Except.ok (Prod.ext missing rfl)
    exact public_missing_endpoint_trace_agrees entryA entryB children same absent doneA doneB
  · by_cases localNode : (view a).localId = (decodedRecord a left).id
    · exact public_local_node_trace_agrees entryA entryB children same missing localNode doneA doneB
    · cases found : findIndex a left with
      | none =>
        cases admit : fits (view a) (expectedEndpoint a) (selectedBucket a left) 0 with
        | false => exact public_new_denied_trace_agrees entryA entryB children same missing localNode found admit doneA doneB
        | true =>
          cases pick : chosenSlot a (selectedBucket a left) with
          | none => exact public_no_slot_trace_agrees entryA entryB children same missing localNode found admit pick doneA doneB
          | some i => exact public_new_install_trace_agrees entryA entryB children same missing localNode found admit pick doneA doneB
      | some i =>
        by_cases fresh : ((view a).slots i).sequence.toNat < left.seq.toNat
        · cases allowed : knownPermitted a i with
          | false => exact public_known_denied_trace_agrees entryA entryB children same missing localNode found fresh allowed doneA doneB
          | true => exact public_known_refresh_trace_agrees entryA entryB children same missing localNode found fresh allowed doneA doneB
        · have stale : left.seq.toNat ≤ ((view a).slots i).sequence.toNat := by omega
          exact public_stale_node_trace_agrees entryA entryB children same missing localNode found stale doneA doneB

/-- Equal public inputs determine every event prefix of the flattened complete
replay, including prefixes whose boundary falls inside a linked child. -/
theorem public_completed_event_prefix_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right)
    {af bf : State} {ta tb : List Event} (doneA : Completed a af ta) (doneB : Completed b bf tb)
    (n : Nat) : ta.take n = tb.take n := by
  rw [public_completed_trace_agrees entryA entryB children same doneA doneB]

theorem public_wrapper_prefix_agrees {a b : State} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry a left) (entryB : Entry b right) (children : CheckedChildren)
    (same : PublicEq a b left right)
    {af bf ua ub : State} {wholeA wholeB headA headB : List Event}
    (doneA : Completed a af wholeA) (doneB : Completed b bf wholeB)
    (prefixA : Replay a.pc (continuation a) a headA ua)
    (prefixB : Replay b.pc (continuation b) b headB ub)
    (sameLength : headA.length = headB.length) : headA = headB :=
  public_replay_prefix_agrees entryA entryB children doneA doneB
    (public_completed_trace_agrees entryA entryB children same doneA doneB) prefixA prefixB sameLength

end Discv5.NodeAdd.ARM64
