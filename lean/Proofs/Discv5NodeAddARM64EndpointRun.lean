import Proofs.Discv5NodeAddARM64Endpoint
import Proofs.Discv5ENREndpointARM64Contract

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (slot write_bytes_preserves_read)
open Discv5.EntrySet.ARM64 (piece read_piece)

set_option maxRecDepth 9500
set_option maxHeartbeats 2000000

theorem spill_saved {s : State} (entry : Entry s enr) : SavedFrame s (spilled s) := by
  refine ⟨(spilled_frame entry 6 (by decide)).loaded entry,fun _ _ => rfl,?_⟩
  intro k fit
  have permissions := read_piece s.mem (stack s) (off:=96+8*k) (width:=8) (by change 96+8*k+8≤224; omega)
    (entry.readGrant (stack s) (by simp [readRegions]))
  have address : (piece (stack s) (96+8*k) 8).base = slot (privateSP s) k := by
    unfold piece slot
    rw [local_base,BitVec.add_assoc,show 96#64 = BitVec.ofNat 64 96 from rfl,← BitVec.ofNat_add]
  rw [address] at permissions
  exact write_bytes_preserves_read _ _ _ _ _ permissions

theorem saved_before_endpoint {s : State} (entry : Entry s enr) {k j : Nat} (slots : k<12) (octet : j<8) :
    ¬(endpointSpill s).Contains (slot (privateSP s) k+BitVec.ofNat 64 j) := by
  intro overlap
  have top := entry.stackLower
  have align : 128 ≤ s.sp.toNat := by omega
  unfold endpointSpill endpointBase at overlap
  have valid : (privateSP s).toNat+128 ≤ 2^64 := by
    unfold privateSP
    rw [BitVec.toNat_sub_of_le align]
    change s.sp.toNat-128+128≤2^64
    have bound := s.sp.isLt
    omega
  have shifted : (slot (privateSP s) k+BitVec.ofNat 64 j).toNat = (privateSP s).toNat+8*k+j := by
    unfold slot
    rw [BitVec.add_assoc,← BitVec.ofNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8*k+j<2^64)]
    rw [Nat.mod_eq_of_lt (by omega : (privateSP s).toNat+(8*k+j)<2^64)]
    omega
  have higher : (privateSP s+96#64).toNat = (privateSP s).toNat+96 := by
    rw [BitVec.toNat_add,show (96#64).toNat=96 from rfl,Nat.mod_eq_of_lt (by omega)]
  change (privateSP s+96#64).toNat ≤ (slot (privateSP s) k+BitVec.ofNat 64 j).toNat ∧ _ at overlap
  rw [shifted,higher] at overlap
  omega


theorem past_child_frame {s : State} (entry : Entry s enr) {a : Address}
    (lower : (Region.mk (stack s).base 96).Contains a) {i : Nat} (fit : i<128) :
    a ≠ privateSP s+BitVec.ofNat 64 i := by
  intro same
  have bounded : (stack s).base.toNat+224≤2^64 := stack_valid entry
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat+96 at lower
  rw [same,local_base,BitVec.add_assoc,show 96#64 = BitVec.ofNat 64 96 from rfl,← BitVec.ofNat_add,
    BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 96+i<2^64),
    Nat.mod_eq_of_lt (by omega : (stack s).base.toNat+(96+i)<2^64)] at lower
  omega

theorem child_frame_outside_endpoint {s : State} (entry : Entry s enr) {a : Address}
    (lower : (Region.mk (stack s).base 96).Contains a) : ¬(endpointSpill s).Contains a := by
  intro inside
  have valid := endpoint_spill_valid entry
  change (endpointBase s).toNat ≤ a.toNat ∧ a.toNat < (endpointBase s).toNat+32 at inside
  obtain ⟨off,eq,fit⟩ : ∃ off : Nat, a = (endpointSpill s).base + BitVec.ofNat 64 off ∧ off<32 := by
    let off := a.toNat-(endpointBase s).toNat
    have fit : off<32 := by omega
    have noWrap : (endpointBase s).toNat+32 ≤ 2^64 := valid
    refine ⟨off,BitVec.eq_of_toNat_eq ?_,fit⟩
    change a.toNat = (endpointBase s+BitVec.ofNat 64 off).toNat
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : off<2^64),
      Nat.mod_eq_of_lt (by omega : (endpointBase s).toNat+off<2^64)]
    omega
  apply past_child_frame entry lower (by omega : 96+off<128)
  rw [eq,endpointSpill,endpointBase,BitVec.add_assoc,show 96#64 = BitVec.ofNat 64 96 from rfl,← BitVec.ofNat_add]

theorem rendered_readable (s : State) (a : Address) (w : Nat)
    (admitted : s.mem.canRead a w = true) :
    (Discv5.ENREndpoint.ARM64.rendered s).canRead a w = true := by
  unfold Discv5.ENREndpoint.ARM64.rendered
  dsimp only
  split
  · unfold Discv5.ENREndpoint.ARM64.ipv4Write Discv5.ENREndpoint.ARM64.clear
    simp only [Discv5.Bucket.ARM64.write64_bytes,Discv5.ENREndpoint.ARM64.write32_bytes]
    repeat apply write_bytes_preserves_read
    exact admitted
  · split
    · unfold Discv5.ENREndpoint.ARM64.ipv6Write Discv5.ENREndpoint.ARM64.clear
      simp only [Discv5.Bucket.ARM64.write64_bytes]
      repeat apply write_bytes_preserves_read
      exact admitted
    · unfold Discv5.ENREndpoint.ARM64.clear
      simp only [Discv5.Bucket.ARM64.write64_bytes]
      repeat apply write_bytes_preserves_read
      exact admitted

theorem endpoint_readable {s t : State} (ready : Discv5.ENREndpoint.ARM64.Entry s)
    {events : List (Observation .endpoint)}
    (done : Discv5.ENREndpoint.ARM64.Completed s t events)
    (a : Address) (n : Nat) (readable : s.mem.canRead a n = true) :
    t.mem.canRead a n = true := by
  obtain ⟨u,run,ret,memory,_⟩ := Discv5.ENREndpoint.ARM64.native_enr ready
  obtain ⟨same,_⟩ := done.1.unique run.replay done.2.1 ret
  rw [same,memory]
  exact rendered_readable s a n readable

structure EndpointPhase (initial t : State) (enr : EthLib.Networking.Enr.Enr) : Prop where
  cursor : Cursor initial 13 t
  sp : t.sp = privateSP initial
  frame : StackFrame initial t.mem
  saved : SavedFrame initial t.mem
  typed : udpProjection enr = .ok (t.readReg64 .x0,
    Discv5.ENREndpoint.ARM64.readEndpoint t.mem (endpointBase initial))
  header : t.readReg64 (.gpr 28) = scratchBase initial
  enrPointer : t.readReg64 (.gpr 19) = enrBase initial
  recordPointer : t.readReg64 (.gpr 20) = recordBase initial
  endpointRead : t.mem.canRead (endpointBase initial) 32 = true
  lowerStack : ∀ a, (Region.mk (stack initial).base 96).Contains a → t.mem.cells a = initial.mem.cells a

theorem convert_endpoint_bounded_recorded {s : State} (entry : Entry s enr) (children : CheckedChildren) :
    ∃ (t : State) (trace : List (Observation .endpoint)),
      Replay s.pc (continuation s) (pushed s 6)
        (([7,8,9,10,11,12].map (marked s)) ++ trace.map (Event.child .endpoint)) t ∧
      EndpointPhase s t enr ∧ trace.length ≤ 23 ∧
      Discv5.ENREndpoint.ARM64.Completed (endpointLinked s) t trace := by
  let u := endpointLinked s
  have prepared := endpoint_setup entry
  have ready := endpoint_entry entry
  obtain ⟨t,events,done,bound,_,_,_⟩ := children.endpoint.termination u ready
  have called : Replay s.pc (continuation s) u (events.map (Event.child .endpoint)) t := by
    simpa only [List.append_nil] using
      (Replay.child (base:=s.pc) (stop:=continuation s) 12 rfl rfl rfl ready done (.done t))
  have before : StackFrame s u.mem := spilled_frame entry 6 (by decide)
  have safety := children.endpoint.memorySafety u t events ready done
  have abi := children.endpoint.abi u t events ready done
  have data := (children.endpoint.reference u t events ready done).1
  have same := before.enrFields entry
  change (t.readReg64 .x0,Discv5.ENREndpoint.ARM64.readEndpoint t.mem (endpointBase s)) =
    Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields u.mem (enrBase s)) at data
  rw [same] at data
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have typed := (udp_projection_eq layout).trans (congrArg Except.ok data.symm)
  have frame : StackFrame s t.mem := by
    refine ⟨?_,fun addr => (safety.2.2 addr).trans (before.perms addr)⟩
    intro addr outside
    exact (safety.2.1 addr (fun hit => outside (endpoint_in_stack entry hit))).trans (before.outside addr outside)
  have saved : SavedFrame s t.mem := by
    have original := spill_saved entry
    have cells (k j : Nat) (fit : k<12) (inside : j<8) :
        t.mem.cells (slot (privateSP s) k+BitVec.ofNat 64 j) =
          (spilled s).cells (slot (privateSP s) k+BitVec.ofNat 64 j) :=
      safety.2.1 _ (saved_before_endpoint entry fit inside)
    refine ⟨frame.loaded entry,?_,?_⟩
    · intro k fit
      exact Discv5.ENREndpoint.ARM64.read64_same _ (cells k · fit ·)
    · intro k fit
      exact (Discv5.ENREndpoint.ARM64.canRead_same _ _ (cells k · fit ·)).trans (original.grants k fit)
  have stableSP : t.sp = privateSP s := congrArg State.sp abi.1
  have kept (r : BitVec 5) (volatile : ¬ Discv5.ENREndpoint.ARM64.Volatile r) :
      t.readReg64 (.gpr r) = u.readReg64 (.gpr r) := by
    have preserved := congrArg (fun x : State => x.regs.read r) abi.1
    unfold Discv5.ENREndpoint.ARM64.Volatile at volatile
    simp only [Discv5.ENREndpoint.ARM64.kept,RegFile.read,if_neg volatile] at preserved
    simp only [State.readReg64,RegFile.read,preserved]
  have pc : t.pc = sitePC s.pc 13 := done.2.1.trans (site_edge _ 12 13 4#64 (by decide))
  refine ⟨t,events,prepared.append called,⟨⟨frame.loaded entry,done.2.2,pc⟩,stableSP,frame,saved,typed,?_,?_,?_,?_,?_⟩,bound,done⟩
  · exact kept 28 (by unfold Discv5.ENREndpoint.ARM64.Volatile; decide)
  · exact kept 19 (by unfold Discv5.ENREndpoint.ARM64.Volatile; decide)
  · exact kept 20 (by unfold Discv5.ENREndpoint.ARM64.Volatile; decide)
  · apply endpoint_readable ready done
    have read := read_piece s.mem (stack s) (off:=192) (width:=32) (by change 192+32≤224; decide)
      (entry.readGrant (stack s) (by simp [readRegions]))
    apply write_bytes_preserves_read
    have eq : (piece (stack s) 192 32).base = endpointBase s := by
      unfold piece endpointBase
      rw [local_base,BitVec.add_assoc]
      rfl
    exact eq ▸ read
  · intro a hit
    apply (safety.2.1 a (child_frame_outside_endpoint entry hit)).trans
    apply Discv5.Copy.ARM64.writeBytes_outside
    rintro ⟨i,fit,eq⟩
    have span : i<96 := by rwa [Discv5.Bucket.ARM64.saved_length] at fit
    exact past_child_frame entry hit (by omega) eq

/-- Projection retaining the established bounded conversion interface. -/
theorem convert_endpoint_bounded {s : State} (entry : Entry s enr) (children : CheckedChildren) :
    ∃ (t : State) (trace : List (Observation .endpoint)),
      Replay s.pc (continuation s) (pushed s 6)
        (([7,8,9,10,11,12].map (marked s)) ++ trace.map (Event.child .endpoint)) t ∧
      EndpointPhase s t enr ∧ trace.length ≤ 23 := by
  obtain ⟨t,trace,run,phase,bound,_⟩ := convert_endpoint_bounded_recorded entry children
  exact ⟨t,trace,run,phase,bound⟩

/-- Projection retaining the endpoint conversion interface. -/
theorem convert_endpoint {s : State} (entry : Entry s enr) (children : CheckedChildren) :
    ∃ (t : State) (trace : List (Observation .endpoint)),
      Replay s.pc (continuation s) (pushed s 6)
        (([7,8,9,10,11,12].map (marked s)) ++ trace.map (Event.child .endpoint)) t ∧
      EndpointPhase s t enr := by
  obtain ⟨t,trace,run,phase,_⟩ := convert_endpoint_bounded entry children
  exact ⟨t,trace,run,phase⟩

theorem no_endpoint_result {s : State} (entry : Entry s enr) (children : CheckedChildren)
    (missing : ∃ ep, udpProjection enr = .ok (0#64,ep)) :
    ∃ t events, Completed s t events ∧ t.readReg64 .x0 = 0#64 ∧
      StackFrame s t.mem ∧ t.sp = s.sp ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) := by
  obtain ⟨u,trace,first,phase⟩ := convert_endpoint entry children
  obtain ⟨ep,unknown⟩ := missing
  have result : u.readReg64 .x0 = 0#64 :=
    congrArg Prod.fst (Except.ok.inj (phase.typed.symm.trans unknown))
  let v := u.setPC (sitePC s.pc 104)
  have step : (program s.pc).evalInst instructions[13]! u = v := by
    change (if u.readReg64 .x0 == 0#64 then u.setPC (u.pc+364#64) else u.advancePC) = _
    rw [if_pos (beq_iff_eq.mpr result),phase.cursor.pc,site_edge _ 13 104 364#64 (by decide)]
  have branch : Replay s.pc (continuation s) u [marked s 13] v := by
    have run := retire_inside entry 13 phase.cursor.image phase.cursor.running phase.cursor.pc step
    change Replay s.pc (continuation s) u [.caller ⟨u.pc,none,none⟩] v at run
    rwa [phase.cursor.pc] at run
  have cursor : AfterCursor s 104 v := ⟨rfl,phase.cursor.running,phase.saved,phase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,code,abi,_,_⟩ := finish entry cursor
  refine ⟨t,_,⟨(prologue entry).append (first.append (branch.append tail)),pc,live⟩,code.trans result,?_,sp,abi⟩
  exact memory.symm ▸ phase.frame

end Discv5.NodeAdd.ARM64
