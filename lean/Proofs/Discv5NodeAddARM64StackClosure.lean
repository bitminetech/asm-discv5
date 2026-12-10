import Proofs.Discv5NodeAddARM64StackCompose

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- Any two actual wrapper replays from the same state are comparable; linked
child completions use the checked child's own deterministic execution. -/
theorem Replay.comparable {initial s a b : State} {xs ys : List Event}
    (entry : Entry initial enr) (children : CheckedChildren)
    (first : Replay initial.pc (continuation initial) s xs a)
    (second : Replay initial.pc (continuation initial) s ys b) :
    (∃ tail, xs = ys ++ tail ∧ Replay initial.pc (continuation initial) b tail a) ∨
    (∃ tail, ys = xs ++ tail ∧ Replay initial.pc (continuation initial) a tail b) := by
  induction first generalizing b ys with
  | done => exact Or.inr ⟨_,by simp,second⟩
  | @next current final events i live inside pc fetch rest ih =>
    cases second with
    | done => exact Or.inl ⟨_,by simp,.next i live inside pc fetch rest⟩
    | next j _ _ pc' fetch' rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      have step : (program initial.pc).evalInst instructions[i.val]! current =
          (program initial.pc).evalInst instructions[j.val]! current := by rw [same]
      rcases ih (step.symm ▸ rest') with ⟨tail,eq,run⟩ | ⟨tail,eq,run⟩
      · left
        exact ⟨tail,by simpa only [same,List.cons_append] using congrArg (List.cons (Event.caller (observe current instructions[j.val]!))) eq,run⟩
      · right
        exact ⟨tail,by simpa only [same,List.cons_append] using congrArg (List.cons (Event.caller (observe current instructions[j.val]!))) eq,run⟩
    | child j bound pc' link ready native tail =>
      exact (child_not_caller entry _ i (pc'.symm.trans pc)).elim
  | @child current middle final events kind observed i bound pc link ready native rest ih =>
    cases second with
    | done => exact Or.inl ⟨_,by simp,.child i bound pc link ready native rest⟩
    | next j _ _ pc' _ _ => exact (child_not_caller entry kind j (pc.symm.trans pc')).elim
    | @child _ other _ otherEvents otherKind otherTrace j bound' pc' link' ready' native' rest' =>
      have addr : sitePC initial.pc i = sitePC initial.pc j := by
        have h := congrArg (fun x : Address => x - 4#64) (link.symm.trans link')
        simpa using h
      have site : i = j := sitePC_injective entry addr
      subst j
      have typeEq : kind = otherKind := Option.some.inj (bound.symm.trans bound')
      subst otherKind
      obtain ⟨stateEq,traceEq⟩ := child_completed_unique children kind ready native native'
      subst other
      subst otherTrace
      rcases ih rest' with ⟨tail,eq,run⟩ | ⟨tail,eq,run⟩
      · left
        exact ⟨tail,by simp only [eq,List.append_assoc],run⟩
      · right
        exact ⟨tail,by simp only [eq,List.append_assoc],run⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- From the saved top pair the following RET reaches the continuation; the
same top-pair state cannot be reached again before that return. -/
theorem saved_top_no_loop {s v w t : State} {events tail : List Event}
    (entry : Entry s enr) (cursor : AfterCursor s 109 v)
    (run : Replay s.pc (continuation s) v events w) (there : w.pc = sitePC s.pc 109)
    (after : Replay s.pc (continuation s) w tail t) (live : t.status = .Running) : v = w := by
  cases run with
  | done => rfl
  | @next current final es site running inside pc fetch rest =>
    have same : site = 109 := sitePC_injective entry (pc.symm.trans cursor.pc)
    subst site
    have nextLive := (rest.append after).starts_running live
    obtain ⟨next,edge,target⟩ := native_noncall_successor cursor.pc (by decide) (by decide) nextLive
    have nextFinal : next = 110 := by
      have only : ∀ i : Site, i.val ∈ wrapperEdges 109 → i = 110 := by decide +kernel
      exact only next edge
    subst next
    have link := restore_link_of_saved entry cursor
    cases rest with
    | done =>
      have impossible : (109 : Site) = 110 := sitePC_injective entry (there.symm.trans target)
      have : (109 : Nat) = 110 := congrArg Fin.val impossible
      contradiction
    | @next current final es site running inside pc fetch rest =>
      have same : site = 110 := sitePC_injective entry (pc.symm.trans target)
      subst site
      have pcReturn : ((program s.pc).evalInst instructions[110]!
          ((program s.pc).evalInst instructions[109]! v)).pc = continuation s := by
        change ((program s.pc).evalInst instructions[109]! v).readReg64 .lr = continuation s
        exact link
      cases rest with
      | done =>
        have out := entry.returnOutside (callerCode s) (by simp [codeRegions])
        apply False.elim
        apply out
        have finalHere : continuation s = sitePC s.pc 109 := pcReturn.symm.trans (by simpa using there)
        rw [finalHere]
        exact caller_inside entry 109
      | next site running inside pc fetch rest => exact (inside pcReturn).elim
      | child site bound pc link ready native rest =>
        exact (child_not_return entry _ (pc.symm.trans pcReturn)).elim
    | child site bound pc link ready native rest =>
      exact (child_not_caller entry _ 110 (pc.symm.trans target)).elim
  | child site bound pc link ready native rest =>
    exact (child_not_caller entry _ 109 (pc.symm.trans cursor.pc)).elim

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- A saved top-pair state reached without an earlier RET is the unique
site-109 state of every actual replay that returns successfully. -/
theorem saved_top_unique_of_no_return {s v w t z : State} {canonical partEvents canonicalTail actualTail : List Event}
    (entry : Entry s enr) (children : CheckedChildren)
    (known : Replay s.pc (continuation s) s canonical v)
    (cursor : AfterCursor s 109 v) (avoid : AvoidFinalReturn s canonical)
    (finish : Replay s.pc (continuation s) v canonicalTail z) (finalLive : z.status = .Running)
    (other : Replay s.pc (continuation s) s partEvents w) (there : w.pc = sitePC s.pc 109)
    (after : Replay s.pc (continuation s) w actualTail t) (actualLive : t.status = .Running) : w = v := by
  rcases known.comparable entry children other with ⟨tail,eq,between⟩ | ⟨tail,_,between⟩
  · have safe : AvoidFinalReturn s tail := by
      intro access member
      apply avoid access
      rw [eq]
      exact List.mem_append_right _ member
    exact (no_top_loop_before_return entry between there cursor.pc safe finish finalLive).1
  · exact (saved_top_no_loop entry cursor between there after actualLive).symm

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- Full native stack composition from one saved-frame witness whose caller
trace contains no earlier RET. The witness remains an explicit proof goal. -/
theorem completed_frame_of_avoiding_saved {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (witness : ∃ v head tail z, Replay s.pc (continuation s) s head v ∧
      AfterCursor s 109 v ∧ AvoidFinalReturn s head ∧
      Replay s.pc (continuation s) v tail z ∧ z.status = .Running) :
    InvariantRetires s.pc (continuation s) (FrameSP s) events.length s t := by
  obtain ⟨saved,canonical,canonicalTail,z,known,cursor,avoid,finish,finalLive⟩ := witness
  apply completed_frame_of_restore_link entry children complete
  intro current head pref here
  obtain ⟨last,tail,after,done⟩ := (complete_and_progress entry children).2 current head pref
  have same := saved_top_unique_of_no_return entry children known cursor avoid finish finalLive pref here after done.2.2
  subst current
  exact restore_link_of_saved entry cursor

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

/-- The saved pair and RET execute as two fetched caller instructions. -/
theorem saved_top_finishes {s v : State} (entry : Entry s enr) (cursor : AfterCursor s 109 v) :
    ∃ t events, Replay s.pc (continuation s) v events t ∧ t.pc = continuation s ∧ t.status = .Running := by
  have aligned : v.spAligned = true := Discv5.Bucket.ARM64.sp_aligned (by rw [cursor.sp]; exact local_aligned entry)
  have left : v.mem.canRead v.sp 8 = true := by
    rw [cursor.sp]
    have grant := cursor.saved.grants 0 (by decide)
    change v.mem.canRead (privateSP s + 0#64) 8 = true at grant
    simpa only [BitVec.add_zero] using grant
  have right : v.mem.canRead (v.sp+8#64) 8 = true := by
    rw [cursor.sp]
    exact cursor.saved.grants 1 (by decide)
  let next := (program s.pc).evalInst instructions[109]! v
  have effect : next =
      (((v.writeReg64 .sp (v.sp+128#64)).writeReg64 (.gpr 29)
        (v.mem.read64 v.sp)).writeReg64 .lr (v.mem.read64 (v.sp+8#64))).advancePC := by
    dsimp [next]
    change (if !v.spAligned then _ else _) = _
    rw [aligned]
    change (if !(v.mem.canRead v.sp 8 && v.mem.canRead (v.sp+8#64) 8) then _ else _) = _
    rw [left,right]
    rfl
  have nextLive : next.status = .Running := by simpa [effect,State.writeReg64,State.advancePC,State.setPC] using cursor.live
  have nextMem : next.mem = v.mem := by simp [effect,State.writeReg64,State.advancePC,State.setPC]
  have first := retire_inside entry 109 cursor.saved.loaded cursor.live cursor.pc (show (program s.pc).evalInst instructions[109]! v = next from rfl)
  obtain ⟨site,edge,target⟩ := native_noncall_successor cursor.pc (by decide) (by decide) nextLive
  have finalSite : site = 110 := by
    have only : ∀ i : Site, i.val ∈ wrapperEdges 109 → i = 110 := by decide +kernel
    exact only site edge
  subst site
  have link : next.readReg64 .lr = continuation s := restore_link_of_saved entry cursor
  have image : ImageLoaded s.pc next.mem := by
    rw [nextMem]
    exact cursor.saved.loaded
  let final := next.setPC (continuation s)
  have ret : (program s.pc).evalInst instructions[110]! next = final := by
    change next.setPC (next.readReg64 .lr) = next.setPC (continuation s)
    rw [link]
  have last := retire_inside entry 110 image nextLive target ret
  exact ⟨final,_,first.append last,rfl,nextLive⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

theorem caller_site_avoid_final {s : State} (entry : Entry s enr) (i : Site) (read write : Option (Address × Nat))
    (notFinal : i.val ≠ 110) :
    AvoidFinalReturn s [.caller ⟨sitePC s.pc i,read,write⟩] := by
  intro access member
  simp only [List.mem_singleton,Event.caller.injEq] at member
  subst access
  intro same
  have equal : i = 110 := sitePC_injective entry same
  exact notFinal (congrArg Fin.val equal)

theorem avoiding_saved_witness_suffices {s : State} (entry : Entry s enr) (children : CheckedChildren)
    (safeWitness : ∃ v head, Replay s.pc (continuation s) s head v ∧
      AfterCursor s 109 v ∧ AvoidFinalReturn s head) :
    ∀ t events, Completed s t events →
      InvariantRetires s.pc (continuation s) (FrameSP s) events.length s t := by
  intro t events complete
  obtain ⟨v,head,run,cursor,safe⟩ := safeWitness
  obtain ⟨z,tail,finish,_,live⟩ := saved_top_finishes entry cursor
  exact completed_frame_of_avoiding_saved entry children complete ⟨v,head,tail,z,run,cursor,safe,finish,live⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

theorem setup_avoids_final {s : State} (entry : Entry s enr) : AvoidFinalReturn s (setupEvents s) := by
  have a0 := caller_site_avoid_final entry 0 none (some (privateSP s,16)) (by decide)
  have a1 := caller_site_avoid_final entry 1 none none (by decide)
  have a2 := caller_site_avoid_final entry 2 none (some (privateSP s+16#64,16)) (by decide)
  have a3 := caller_site_avoid_final entry 3 none (some (privateSP s+32#64,16)) (by decide)
  have a4 := caller_site_avoid_final entry 4 none (some (privateSP s+48#64,16)) (by decide)
  have a5 := caller_site_avoid_final entry 5 none (some (privateSP s+64#64,16)) (by decide)
  have a6 := caller_site_avoid_final entry 6 none (some (privateSP s+80#64,16)) (by decide)
  have all := a0.append (a1.append (a2.append (a3.append (a4.append (a5.append a6)))))
  simpa [setupEvents,saveEvents,marked,sitePC,List.append_assoc] using all

theorem equal_avoids_final {s : State} (entry : Entry s enr) : AvoidFinalReturn s (equalEvents s) := by
  have a13 := caller_site_avoid_final entry 13 none none (by decide)
  have a14 := caller_site_avoid_final entry 14 (some (scratchBase s+8#64,8)) none (by decide)
  have a15 := caller_site_avoid_final entry 15 none none (by decide)
  have a16 := caller_site_avoid_final entry 16 none none (by decide)
  have a17 := caller_site_avoid_final entry 17 none none (by decide)
  have a18 := caller_site_avoid_final entry 18 none none (by decide)
  have all := a13.append (a14.append (a15.append (a16.append (a17.append a18))))
  simpa [equalEvents,marked,List.append_assoc] using all

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

/-- The five pair loads preceding the top pair do not execute RET. -/
theorem restore_body_avoids_final {s : State} (entry : Entry s enr) :
    AvoidFinalReturn s (restoreTrace s 5) := by
  have each (n : Nat) (small : n<5) : AvoidFinalReturn s [.caller (restoreAccess s n)] := by
    apply caller_site_avoid_final entry (restoreSite n)
    change (104+n)%111 ≠ 110
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  have all := (each 0 (by decide)).append ((each 1 (by decide)).append
    ((each 2 (by decide)).append ((each 3 (by decide)).append (each 4 (by decide)))))
  simpa [restoreTrace,List.append_assoc] using all

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- The missing-endpoint route reaches the saved top pair before any RET. -/
theorem missing_avoiding_saved_witness {s : State} (entry : Entry s enr) (children : CheckedChildren)
    (missing : ∃ ep, udpProjection enr = .ok (0#64,ep)) :
    ∃ v head, Replay s.pc (continuation s) s head v ∧ AfterCursor s 109 v ∧ AvoidFinalReturn s head := by
  obtain ⟨v,trace,convert,phase,_,_⟩ := convert_endpoint_bounded_recorded entry children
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
  obtain ⟨pop,saved⟩ := popBody entry cursor 5 (by decide)
  have a := setup_avoids_final entry
  have b := marked_events_avoid_final entry [7,8,9,10,11,12] (by decide)
  have c := child_events_avoid_final s .endpoint trace
  have d := marked_events_avoid_final entry [13] (by decide)
  have e := restore_body_avoids_final entry
  refine ⟨_,_,(prologue entry).append (convert.append (branch.append pop)),saved,?_⟩
  simpa using a.append (b.append (c.append (d.append e)))

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- The local-node rejection reaches the saved top pair before any RET. -/
theorem local_avoiding_saved_witness {s : State} (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (localNode : (view s).localId = (decodedRecord s enr).id) :
    ∃ v head, Replay s.pc (continuation s) s head v ∧ AfterCursor s 109 v ∧ AvoidFinalReturn s head := by
  obtain ⟨a,epTrace,convert,ep,_,_⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,_,_⟩ := compare_local_bounded_recorded entry children ep nonzero
  have localId : (view s).localId = Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := localNode
  have hit : b.readReg64 .x0 ≠ 0#64 := by
    rw [self.result,self.identityStable,if_pos localId]
    decide
  obtain ⟨checking,cursor⟩ := self_test entry self
  rw [if_neg hit] at cursor
  have ready : AfterCursor s 104 (afterSelfTest s b) := ⟨cursor.pc,cursor.running,self.saved,self.sp⟩
  obtain ⟨pop,saved⟩ := popBody entry ready 5 (by decide)
  have a0 := setup_avoids_final entry
  have a1 := marked_events_avoid_final entry [7,8,9,10,11,12] (by decide)
  have a2 := child_events_avoid_final s .endpoint epTrace
  have a3 := equal_avoids_final entry
  have a4 := child_events_avoid_final s .equal eqTrace
  have a5 := marked_events_avoid_final entry [19,20,21] (by decide)
  have a6 := restore_body_avoids_final entry
  refine ⟨_,_,(prologue entry).append (convert.append (comparison.append (checking.append pop))),saved,?_⟩
  simpa [List.append_assoc] using a0.append (a1.append (a2.append (a3.append (a4.append (a5.append a6)))))

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Endpoint conversion, equality and node search reach the routing branch
without executing the wrapper RET. -/
theorem foreign_avoiding_route {s : State} (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) :
    ∃ v head, Replay s.pc (continuation s) s head v ∧ RoutePhase s v enr ∧ AvoidFinalReturn s head := by
  obtain ⟨a,epTrace,convert,ep,_,_⟩ := convert_endpoint_bounded_recorded entry children
  obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
  have projected := udp_projection_eq layout
  have value : a.readReg64 .x0 = (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 :=
    congrArg Prod.fst (Except.ok.inj (ep.typed.symm.trans projected))
  have nonzero : a.readReg64 .x0 ≠ 0#64 := value.symm ▸ available
  obtain ⟨b,eqTrace,comparison,self,_,_⟩ := compare_local_bounded_recorded entry children ep nonzero
  have foreign' : (view s).localId ≠ Discv5.LogDistance.ARM64.readNodeId s.mem (enrBase s) := foreign
  obtain ⟨c,routeEvents,routing,phase,recorded,_⟩ := route_bounded_recorded entry children self foreign'
  obtain ⟨_,childEvents,eq,_⟩ := recorded
  have a0 := setup_avoids_final entry
  have a1 := marked_events_avoid_final entry [7,8,9,10,11,12] (by decide)
  have a2 := child_events_avoid_final s .endpoint epTrace
  have a3 := equal_avoids_final entry
  have a4 := child_events_avoid_final s .equal eqTrace
  have a5 := marked_events_avoid_final entry [19,20,21,22,23,24] (by decide)
  have a6 := child_events_avoid_final s .find childEvents
  have a7 := marked_events_avoid_final entry [25,26] (by decide)
  refine ⟨c,_,(prologue entry).append (convert.append (comparison.append routing)),phase,?_⟩
  rw [eq]
  simpa [List.append_assoc] using a0.append (a1.append (a2.append (a3.append (a4.append (a5.append (a6.append a7))))))

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem known_compare_avoids_final {s : State} (entry : Entry s enr) (i : Nat) :
    AvoidFinalReturn s (knownTrace s i) := by
  have a := caller_site_avoid_final entry 27 (some (slotAddress (view s) i+112#64,8)) none (by decide)
  have b := caller_site_avoid_final entry 28 (some (enrBase s+72#64,8)) none (by decide)
  have c := caller_site_avoid_final entry 29 none none (by decide)
  simpa [knownTrace,marked,List.append_assoc] using a.append (b.append c)

theorem stale_avoiding_saved_witness {s : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id)
    (known : findIndex s enr = some i) (stale : enr.seq.toNat ≤ ((view s).slots i).sequence.toNat) :
    ∃ v head, Replay s.pc (continuation s) s head v ∧ AfterCursor s 109 v ∧ AvoidFinalReturn s head := by
  obtain ⟨u,head,first,phase,safe⟩ := foreign_avoiding_route entry children available foreign
  obtain ⟨compared,at30⟩ := known_cmp entry phase known
  have width : (incomingSequence enr).toNat = enr.seq.toNat := by
    unfold incomingSequence
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    exact enr.seq.toBitVec.isLt
  have test : ConditionHolds .LS (knownCmp s u enr i).pstate = true := by
    change ConditionHolds .LS (Discv5.Model.Closer.ARM64.compareFlags
      (incomingSequence enr) ((view s).slots i).sequence) = true
    rw [cmp_ls,width,decide_eq_true stale]
  obtain ⟨branch,at104⟩ := at30.conditional (j:=104) entry .LS 296#64 true rfl test (by decide)
  let v := (knownCmp s u enr i).setPC (sitePC s.pc 104)
  have cursor : AfterCursor s 104 v := ⟨at104.pc,at104.running,phase.saved,phase.sp⟩
  obtain ⟨pop,saved⟩ := popBody entry cursor 5 (by decide)
  have cmpSafe := known_compare_avoids_final entry i
  have branchSafe := marked_events_avoid_final entry [30] (by decide)
  have popSafe := restore_body_avoids_final entry
  refine ⟨_,_,first.append (compared.append (branch.append pop)),saved,?_⟩
  simpa [List.append_assoc] using safe.append (cmpSafe.append (branchSafe.append popSafe))

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem known_fits_setup_avoids_final {s : State} (entry : Entry s enr) (i : Nat) :
    AvoidFinalReturn s (knownFitsEvents s i) := by
  have a := known_compare_avoids_final entry i
  have b := marked_events_avoid_final entry [30,31,32] (by decide)
  have c := caller_site_avoid_final entry 33 (some (slotAddress (view s) i+105#64,1)) none (by decide)
  have d := marked_events_avoid_final entry [34,35] (by decide)
  simpa [knownFitsEvents,marked,List.append_assoc] using a.append (b.append (c.append d))

theorem known_fit_avoids_final {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat) :
    ∃ v events, Replay s.pc (continuation s) u events v ∧ KnownFitsPhase s v i ∧ AvoidFinalReturn s events := by
  obtain ⟨v,events,run,next,recorded,_⟩ := known_fit_route_bounded_recorded entry children phase known fresh
  obtain ⟨_,childEvents,tail,eq,_,choice⟩ := recorded
  have a := known_fits_setup_avoids_final entry i
  have b := child_events_avoid_final s .fits childEvents
  have c : AvoidFinalReturn s tail := by
    rcases choice with rfl | rfl
    · simpa [marked] using marked_events_avoid_final entry [36,37,38] (by decide)
    · simpa [marked] using marked_events_avoid_final entry [36,37,38,39] (by decide)
  exact ⟨v,events,run,next,eq.symm ▸ a.append (b.append c)⟩

theorem known_denied_avoiding_saved_witness {s : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat) (denied : knownPermitted s i = false) :
    ∃ v head, Replay s.pc (continuation s) s head v ∧ AfterCursor s 109 v ∧ AvoidFinalReturn s head := by
  obtain ⟨u,head,first,phase,safe⟩ := foreign_avoiding_route entry children available foreign
  obtain ⟨v,events,fitTrace,fitPhase,fitSafe⟩ := known_fit_avoids_final entry children phase known fresh
  have atReturn := fitPhase.cursor
  change Cursor s (if knownPermitted s i then 83 else 104) v at atReturn
  simp only [denied,Bool.false_eq_true,if_false] at atReturn
  have cursor : AfterCursor s 104 v := ⟨atReturn.pc,atReturn.running,fitPhase.saved,fitPhase.sp⟩
  obtain ⟨pop,saved⟩ := popBody entry cursor 5 (by decide)
  have popSafe := restore_body_avoids_final entry
  exact ⟨_,_,first.append (fitTrace.append pop),saved,safe.append (fitSafe.append popSafe)⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem new_fit_avoids_final {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : RoutePhase s u enr) (new : findIndex s enr = none) :
    ∃ v events, Replay s.pc (continuation s) u events v ∧ NewFitsPhase s v enr ∧ AvoidFinalReturn s events := by
  obtain ⟨v,events,run,next,recorded,_⟩ := new_fit_route_bounded_recorded entry children phase new
  obtain ⟨_,bucketEvents,_,fitEvents,eq,_,_,_⟩ := recorded
  have a := caller_site_avoid_final entry 40 (some (scratchBase s+8#64,8)) none (by decide)
  have b := marked_events_avoid_final entry [41,42] (by decide)
  have c := child_events_avoid_final s .bucket bucketEvents
  have d := marked_events_avoid_final entry [43,44,45,46,47,48] (by decide)
  have e := child_events_avoid_final s .fits fitEvents
  have f := marked_events_avoid_final entry [49] (by decide)
  refine ⟨v,events,run,next,?_⟩
  rw [eq]
  simpa [marked,List.append_assoc] using a.append (b.append (c.append (d.append (e.append f))))

theorem new_denied_avoiding_saved_witness {s : State} (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) (new : findIndex s enr = none)
    (denied : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = false) :
    ∃ v head, Replay s.pc (continuation s) s head v ∧ AfterCursor s 109 v ∧ AvoidFinalReturn s head := by
  obtain ⟨u,head,first,phase,safe⟩ := foreign_avoiding_route entry children available foreign
  obtain ⟨v,events,fitTrace,fitPhase,fitSafe⟩ := new_fit_avoids_final entry children phase new
  have atReturn := fitPhase.cursor
  simp only [denied,Bool.false_eq_true,if_false] at atReturn
  have cursor : AfterCursor s 104 v := ⟨atReturn.pc,atReturn.running,fitPhase.saved,fitPhase.sp⟩
  obtain ⟨pop,saved⟩ := popBody entry cursor 5 (by decide)
  have popSafe := restore_body_avoids_final entry
  exact ⟨_,_,first.append (fitTrace.append pop),saved,safe.append (fitSafe.append popSafe)⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)
open Discv5.Reference.NodeCount (resultAddress)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem member_free_avoiding {s u : State} {bucket : Address} (entry : Entry s enr)
    (phase : CountPhase s u 54 bucket 1) (openSlot : (countView s bucket 1).count<16) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ Selected s t bucket ∧
      AvoidFinalReturn s events ∧ events.length ≤ 5 := by
  obtain ⟨tested,at56⟩ := count_members_test entry phase
  have carry : ConditionHolds .CS (afterMembersCmp s u).pstate = false := by
    change (compareFlags (u.readReg64 .x0) 16#64).c = false
    rw [compare_carry,phase.count,expected_count_nat]
    exact decide_eq_false (by change ¬16≤(countView s bucket 1).count; omega)
  obtain ⟨guard,at57⟩ := at56.conditional (j:=57) entry .CS 12#64 false rfl carry (by decide)
  obtain ⟨marker,at58⟩ := at57.literalByte (j:=58) entry 23 1 (by decide) rfl (by decide)
  obtain ⟨jump,at68⟩ := at58.jump (j:=68) entry 40#64 rfl (by decide)
  refine ⟨_,_,tested.append (guard.append (marker.append jump)),⟨at68,phase.sp,phase.frame,
    phase.saved,phase.endpoint,phase.endpointRead,?_,?_,?_,?_,?_,?_⟩,(marked_events_avoid_final entry [54,55,56,57,58] (by decide)),?_⟩
  · exact phase.header
  · exact phase.remote
  · exact phase.record
  · exact phase.bucketReg
  · rw [chosenKind,if_pos openSlot]
    exact write_same _ 23 _ (sitePC s.pc 58) (by decide)
  · rw [chosenSlot,if_pos openSlot]
    exact (write_same u 21 (u.readReg64 .x1) (sitePC s.pc 55) (by decide)).trans phase.free

  · simp


theorem select_replacement_avoiding {s u : State} {bucket : Address} (entry : Entry s enr)
    (phase : CountPhase s u 63 bucket 2) (saturated : 16≤(countView s bucket 1).count) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ Selected s t bucket ∧
      AvoidFinalReturn s events ∧ events.length ≤ 5 := by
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
      phase.bucketReg,?_,?_⟩,(marked_events_avoid_final entry [63,64,65,67] (by decide)),?_⟩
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
      phase.bucketReg,?_,?_⟩,(marked_events_avoid_final entry [63,64,65,66,67] (by decide)),?_⟩
    · rw [kind]
      exact write_same _ 23 _ (sitePC s.pc 68) (by decide)
    · unfold chosenSlot
      rw [if_neg (by omega : ¬(countView s bucket 1).count<16),if_neg free]
      exact (write_same ((afterReplacementCmp s u).setPC (sitePC s.pc 66)) 21
        (u.readReg64 .x2) (sitePC s.pc 67) (by decide)).trans phase.oldest
    · simp


end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem selection_avoids_final {s u : State} (entry : Entry s enr) (children : CheckedChildren)
    (phase : NewFitsPhase s u enr)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ Selected s t (selectedBucket s enr) ∧
      AvoidFinalReturn s events := by
  obtain ⟨t,head,ran,count,⟨trace,headEq,_,_⟩,_⟩ := count_members_bounded_recorded entry children phase allowed
  have headSafe : AvoidFinalReturn s head := by
    rw [headEq]
    exact (marked_events_avoid_final entry [50,51,52,53] (by decide)).append (child_events_avoid_final s .count trace)
  by_cases free : (countView s (selectedBucket s enr) 1).count < 16
  · obtain ⟨endState,tail,finish,chosen,tailSafe,_⟩ := member_free_avoiding entry count free
    exact ⟨endState,_,ran.append finish,chosen,headSafe.append tailSafe⟩
  · obtain ⟨v,extra,continued,replacement,⟨extraTrace,extraEq,_,_⟩,_⟩ :=
      count_replacements_bounded_recorded entry children count (by omega)
    have extraSafe : AvoidFinalReturn s extra := by
      rw [extraEq]
      exact (marked_events_avoid_final entry [54,55,56,59,60,61,62] (by decide)).append
        (child_events_avoid_final s .count extraTrace)
    obtain ⟨endState,tail,finish,chosen,tailSafe,_⟩ := select_replacement_avoiding entry replacement (by omega)
    exact ⟨endState,_,ran.append (continued.append finish),chosen,headSafe.append (extraSafe.append tailSafe)⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem no_slot_avoiding_saved_witness {s : State} (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) (new : findIndex s enr = none)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true)
    (absent : chosenSlot s (selectedBucket s enr) = none) :
    ∃ v head, Replay s.pc (continuation s) s head v ∧ AfterCursor s 109 v ∧ AvoidFinalReturn s head := by
  obtain ⟨u,head,first,phase,safe⟩ := foreign_avoiding_route entry children available foreign
  obtain ⟨v,events,fitTrace,fitPhase,fitSafe⟩ := new_fit_avoids_final entry children phase new
  obtain ⟨w,selectionEvents,selection,selected,selectionSafe⟩ := selection_avoids_final entry children fitPhase allowed
  obtain ⟨test,atReturn⟩ := select_test entry selected
  rw [if_pos absent] at test atReturn
  let ready := (Discv5.Model.NodeCount.ARM64.writeAt w 0 0#64 (sitePC s.pc 69)).setPC (sitePC s.pc 104)
  have cursor : AfterCursor s 104 ready := ⟨atReturn.pc,atReturn.running,selected.saved,selected.sp⟩
  obtain ⟨pop,saved⟩ := popBody entry cursor 5 (by decide)
  have testSafe := marked_events_avoid_final entry [68,69] (by decide)
  have popSafe := restore_body_avoids_final entry
  refine ⟨_,_,first.append (fitTrace.append (selection.append (test.append pop))),saved,?_⟩
  simpa [marked,List.append_assoc] using safe.append (fitSafe.append (selectionSafe.append (testSafe.append popSafe)))

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)
open Discv5.EntrySet.ARM64 (piece)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem copy_identifier_avoiding {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 83 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 87 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i) (Discv5.Copy.ARM64.readBytes u.mem (enrBase s) 32) ∧ AvoidFinalReturn s events ∧ events.length ≤ 168 := by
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
  obtain ⟨t,events,copy,next,mem,cap,_⟩ := advance_copy_bounded_recorded (call:=86) entry children phase fit
    (by change 0+32≤448; decide) (by decide) rfl (by decide) ready
    ⟨rfl,rfl.trans phase.remote,rfl.trans phase.record,rfl.trans phase.chosen⟩
  have loaned : AvoidFinalReturn s ([83,84,85,86].map (marked s) ++ events.map (Event.child .copy)) :=
    (marked_events_avoid_final entry [83,84,85,86] (by decide)).append (child_events_avoid_final s .copy events)
  refine ⟨t,_,dest.append (src.append (len.append (invoke.append copy))),next,?_,loaned,?_⟩
  · change t.mem = u.mem.writeBytes _ _ at mem
    simpa only [piece,enrInput,BitVec.add_zero] using mem
  · change events.length ≤ 164 at cap
    simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega


theorem copy_public_key_avoiding {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 87 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 91 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+32#64)
        (Discv5.Copy.ARM64.readBytes u.mem (enrBase s+32#64) 33) ∧ AvoidFinalReturn s events ∧ events.length ≤ 173 := by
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
  obtain ⟨t,events,copy,next,mem,cap,_⟩ := advance_copy_bounded_recorded (call:=90) entry children phase fit
    (by change 32+33≤448; decide) (by decide) rfl (by decide) ready
    ⟨rfl,rfl.trans phase.remote,rfl.trans phase.record,rfl.trans phase.chosen⟩
  have loaned : AvoidFinalReturn s ([87,88,89,90].map (marked s) ++ events.map (Event.child .copy)) :=
    (marked_events_avoid_final entry [87,88,89,90] (by decide)).append (child_events_avoid_final s .copy events)
  refine ⟨t,_,dest.append (src.append (len.append (invoke.append copy))),next,mem,loaned,?_⟩
  change events.length ≤ 169 at cap
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega


theorem copy_endpoint_avoiding {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : CopyPhase s u 91 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 95 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+72#64)
        (Discv5.Copy.ARM64.readBytes u.mem (endpointBase s) 32) ∧ AvoidFinalReturn s events ∧ events.length ≤ 168 := by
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
  obtain ⟨t,events,copy,next,mem,cap,_⟩ := advance_copy_bounded_recorded (call:=94) entry children phase fit
    (by change 72+32≤448; decide) (by decide) rfl (by decide) ready
    ⟨rfl,rfl.trans phase.remote,rfl.trans phase.record,rfl.trans phase.chosen⟩
  have loaned : AvoidFinalReturn s ([91,92,93,94].map (marked s) ++ events.map (Event.child .copy)) :=
    (marked_events_avoid_final entry [91,92,93,94] (by decide)).append (child_events_avoid_final s .copy events)
  refine ⟨t,_,dest.append (src.append (len.append (invoke.append copy))),next,mem,loaned,?_⟩
  change events.length ≤ 164 at cap
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  omega


end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (write64_bytes wordBytes)
open Discv5.EntrySet.ARM64 (piece)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem store_record_sequence_avoiding {s u : State} {i : Nat} (entry : Entry s enr)
    (fit : i<442) (phase : CopyPhase s u 95 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 97 i ∧
      t.mem = u.mem.write64 (slotAddress (view s) i+112#64) (incomingSequence enr) ∧ AvoidFinalReturn s events ∧ events.length ≤ 2 := by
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
  exact ⟨_,_,read.append write,stage.afterWord entry fit (off:=112) (by decide) _ at97,rfl,((caller_site_avoid_final entry 95 (some (enrBase s+72#64,8)) none (by decide)).append (caller_site_avoid_final entry 96 none (some (slotAddress (view s) i+112#64,8)) (by decide))),by simp⟩


theorem store_record_length_avoiding {s u : State} {i : Nat} (entry : Entry s enr)
    (fit : i<442) (phase : CopyPhase s u 97 i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ PayloadPhase s t i ∧
      t.mem = u.mem.write64 (slotAddress (view s) i+136#64) (recordLengthWord s) ∧ AvoidFinalReturn s events ∧ events.length ≤ 2 := by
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
  exact ⟨_,_,read.append write,⟨stage.afterWord entry fit (off:=136) (by decide) _ at99,new⟩,rfl,((caller_site_avoid_final entry 97 (some (recordBase s+16#64,8)) none (by decide)).append (caller_site_avoid_final entry 98 none (some (slotAddress (view s) i+136#64,8)) (by decide))),by simp⟩


theorem copy_payload_prepared_avoiding {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i<442) (phase : PayloadPhase s u i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 103 i ∧
      t.mem = u.mem.writeBytes (slotAddress (view s) i+144#64)
        (Discv5.Copy.ARM64.readBytes u.mem (payloadBase s) (recordLength s)) ∧
      ∃ v head tail, events = head++tail ∧ Replay s.pc (continuation s) u head v ∧
        Replay s.pc (continuation s) v tail t ∧ CopySetup s v i 144 (recordPayload s) 103 ∧ AvoidFinalReturn s events ∧ events.length ≤ 1508 := by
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
  obtain ⟨t,events,copy,next,mem,cap,_⟩ := advance_copy_bounded_recorded (call:=102) entry children phase.ready fit
    (by change 144+recordLength s≤448; have := entry.recordBound.2; omega) (by decide)
    rfl (by decide) ready
    ⟨rfl,rfl.trans phase.ready.remote,rfl.trans phase.ready.record,rfl.trans phase.ready.chosen⟩
  refine ⟨t,_,read.append (added.append (dest.append (invoke.append copy))),next,mem,
    v,_,_,by simp,read.append (added.append (dest.append invoke)),copy,ready,
    ((caller_site_avoid_final entry 99 (some (recordBase s+8#64,8)) none (by decide)).append
      ((marked_events_avoid_final entry [100,101,102] (by decide)).append
        (child_events_avoid_final s .copy events))),?_⟩
  change events.length ≤ 5 * recordLength s + 4 at cap
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
  have sizeBound := entry.recordBound.2
  omega


end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem commit_avoids_final {s u : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (fit : i < 442) (phase : CopyPhase s u 83 i) :
    ∃ v events, Replay s.pc (continuation s) u events v ∧ AfterCursor s 104 v ∧ AvoidFinalReturn s events := by
  obtain ⟨a,events1,seg1,at87,_,safe1,_⟩ := copy_identifier_avoiding entry children fit phase
  obtain ⟨b,events2,seg2,at91,_,safe2,_⟩ := copy_public_key_avoiding entry children fit at87
  obtain ⟨c,events3,seg3,at95,_,safe3,_⟩ := copy_endpoint_avoiding entry children fit at91
  obtain ⟨d,events4,seg4,at97,_,safe4,_⟩ := store_record_sequence_avoiding entry fit at95
  obtain ⟨e,events5,seg5,at99,_,safe5,_⟩ := store_record_length_avoiding entry fit at97
  obtain ⟨f,events6,seg6,at103,_,_,_,_,_,_,_,_,safe6,_⟩ := copy_payload_prepared_avoiding entry children fit at99
  obtain ⟨move,at104⟩ := at103.cursor.move (j:=104) entry 0 21 (by decide) rfl (by decide)
  rw [at103.chosen] at move at104
  let v := writeAt f 0 (slotAddress (view s) i) (sitePC s.pc 104)
  have ready : AfterCursor s 104 v := ⟨at104.pc,at104.running,at103.saved,at103.sp⟩
  have moveSafe := marked_events_avoid_final entry [103] (by decide)
  refine ⟨v,_,seg1.append (seg2.append (seg3.append (seg4.append (seg5.append (seg6.append move))))),ready,?_⟩
  simpa [marked,List.append_assoc] using safe1.append (safe2.append (safe3.append (safe4.append (safe5.append (safe6.append moveSafe)))))

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem known_refresh_avoiding_saved_witness {s : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) (known : findIndex s enr = some i)
    (fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat) (allowed : knownPermitted s i = true) :
    ∃ v head, Replay s.pc (continuation s) s head v ∧ AfterCursor s 109 v ∧ AvoidFinalReturn s head := by
  obtain ⟨u,head,first,phase,safe⟩ := foreign_avoiding_route entry children available foreign
  obtain ⟨v,events,fitTrace,fitPhase,fitSafe⟩ := known_fit_avoids_final entry children phase known fresh
  have fit : i<442 := find_in_range (table:=(view s)) (record:=decodedRecord s enr) known
  obtain ⟨ready,commitEvents,commit,cursor,commitSafe⟩ := commit_avoids_final entry children fit (known_commit fitPhase allowed)
  obtain ⟨pop,saved⟩ := popBody entry cursor 5 (by decide)
  have popSafe := restore_body_avoids_final entry
  exact ⟨_,_,first.append (fitTrace.append (commit.append pop)),saved,
    safe.append (fitSafe.append (commitSafe.append popSafe))⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in write64_bytes wordBytes)
open Discv5.EntrySet.ARM64 (piece within_piece read_piece)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem clear_slot_avoiding {s u : State} {bucket : Address} (entry : Entry s enr) (children : CheckedChildren)
    (phase : Selected s u bucket) {i : Nat} (chosen : chosenSlot s bucket = some i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 73 i bucket ∧
      t.mem = Discv5.Zero.ARM64.fill u.mem (slotAddress (view s) i) 448 ∧ AvoidFinalReturn s events ∧ events.length ≤ 1801 := by
  obtain ⟨t,events,ran,pc,live,sp,exactMem,_,stable,perms,keep,_,limit⟩ := zero_run_bounded_recorded entry children phase chosen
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
    (Discv5.ENREndpoint.ARM64.canRead_same _ _ same).trans phase.endpointRead,?_,?_,?_⟩,?_,?_,?_,?_⟩,exactMem,(marked_events_avoid_final entry [68,69,70,71,72] (by decide)).append (child_events_avoid_final s .zero events),?_⟩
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


theorem tag_slot_avoiding {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 73 i bucket) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 75 i bucket ∧
      t.mem = tagSlot s i bucket u.mem ∧ AvoidFinalReturn s events ∧ events.length ≤ 2 := by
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
        ((stable 104 (by decide) _ _ a timer).trans (phase.refresh a timer))⟩,rfl,(caller_site_avoid_final entry 73 none (some (slotAddress (view s) i+104#64,1)) (by decide)).append (caller_site_avoid_final entry 74 none (some (slotAddress (view s) i+105#64,1)) (by decide)),by simp⟩


theorem stamp_slot_avoiding {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 75 i bucket) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ InstallPhase s t 78 i bucket ∧
      t.readReg64 (.gpr 9)=now s ∧ t.mem = stampSlot s i u.mem ∧ AvoidFinalReturn s events ∧ events.length ≤ 3 := by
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
  exact ⟨_,_,loaded.append (wrote.append finished),at78,timestamp,rfl,(caller_site_avoid_final entry 75 (some (scratchBase s+24#64,8)) none (by decide)).append ((caller_site_avoid_final entry 76 none (some (slotAddress (view s) i+120#64,8)) (by decide)).append (caller_site_avoid_final entry 77 none (some (slotAddress (view s) i+128#64,8)) (by decide))),by simp⟩


theorem schedule_refresh_avoiding {s u : State} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (phase : InstallPhase s u 78 i bucket)
    (stamp : u.readReg64 (.gpr 9)=now s) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 83 i ∧
      t.mem=refreshedSchedule s u.mem ∧ AvoidFinalReturn s events ∧ events.length ≤ 5 := by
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
      phase.run.remote,phase.run.record,phase.run.chosen⟩,?_,(caller_site_avoid_final entry 78 (some (scratchBase s+8#64,8)) none (by decide)).append ((caller_site_avoid_final entry 79 (some (stateBase s+168#64,8)) none (by decide)).append ((marked_events_avoid_final entry [80,81] (by decide)).append (caller_site_avoid_final entry 82 none (some (stateBase s+168#64,8)) (by decide)))),by simp⟩
    exact (if_pos empty).symm
  · rw [if_neg empty] at branch after
    exact ⟨_,_,pointer.append (timer.append branch),
      ⟨after,phase.run.sp,phase.run.frame,phase.run.saved,phase.run.endpoint,phase.run.endpointRead,
        phase.run.remote,phase.run.record,phase.run.chosen⟩,(if_neg empty).symm,(caller_site_avoid_final entry 78 (some (scratchBase s+8#64,8)) none (by decide)).append ((caller_site_avoid_final entry 79 (some (stateBase s+168#64,8)) none (by decide)).append (marked_events_avoid_final entry [80] (by decide))),by simp⟩


end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem install_ready_avoiding {s u : State} {bucket : Address} (entry : Entry s enr) (children : CheckedChildren)
    (phase : Selected s u bucket) {i : Nat} (chosen : chosenSlot s bucket = some i) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ CopyPhase s t 83 i ∧ AvoidFinalReturn s events := by
  have fit := chosen_in_range chosen
  obtain ⟨a,events1,zero,at73,_,e1,_⟩ := clear_slot_avoiding entry children phase chosen
  obtain ⟨b,events2,tag,at75,_,e2,_⟩ := tag_slot_avoiding entry fit at73
  obtain ⟨c,events3,stamp,at78,tick,_,e3,_⟩ := stamp_slot_avoiding entry fit at75
  obtain ⟨t,events4,refresh,at83,_,e4,_⟩ := schedule_refresh_avoiding entry fit at78 tick
  exact ⟨t,_,zero.append (tag.append (stamp.append refresh)),at83,e1.append (e2.append (e3.append e4))⟩

theorem new_install_avoiding_saved_witness {s : State} {i : Nat} (entry : Entry s enr) (children : CheckedChildren)
    (available : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 ≠ 0#64)
    (foreign : (view s).localId ≠ (decodedRecord s enr).id) (new : findIndex s enr = none)
    (allowed : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 = true)
    (chosen : chosenSlot s (selectedBucket s enr) = some i) :
    ∃ v head, Replay s.pc (continuation s) s head v ∧ AfterCursor s 109 v ∧ AvoidFinalReturn s head := by
  obtain ⟨u,head,first,phase,safe⟩ := foreign_avoiding_route entry children available foreign
  obtain ⟨v,events,fitTrace,fitPhase,fitSafe⟩ := new_fit_avoids_final entry children phase new
  obtain ⟨w,selectionEvents,selection,selected,selectionSafe⟩ := selection_avoids_final entry children fitPhase allowed
  obtain ⟨x,installEvents,install,ready,installSafe⟩ := install_ready_avoiding entry children selected chosen
  have fit : i<442 := chosen_in_range chosen
  obtain ⟨final,commitEvents,commit,cursor,commitSafe⟩ := commit_avoids_final entry children fit ready
  obtain ⟨pop,saved⟩ := popBody entry cursor 5 (by decide)
  have popSafe := restore_body_avoids_final entry
  exact ⟨_,_,first.append (fitTrace.append (selection.append (install.append (commit.append pop)))),saved,
    safe.append (fitSafe.append (selectionSafe.append (installSafe.append (commitSafe.append popSafe))))⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- Every routing decision reaches the saved top pair without an earlier RET. -/
theorem avoiding_saved_witness {s : State} (entry : Entry s enr) (children : CheckedChildren) :
    ∃ v head, Replay s.pc (continuation s) s head v ∧ AfterCursor s 109 v ∧ AvoidFinalReturn s head := by
  by_cases missing : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).1 = 0#64
  · obtain ⟨ip4,ip6,udp4,udp6,layout⟩ := entry.endpointFields
    have projected := udp_projection_eq layout
    have absent : ∃ ep, udpProjection enr = .ok (0#64,ep) := by
      refine ⟨(Discv5.ENREndpoint.reference
        (Discv5.ENREndpoint.ARM64.fields s.mem (enrBase s))).2,?_⟩
      rw [projected]
      exact congrArg Except.ok (Prod.ext missing rfl)
    exact missing_avoiding_saved_witness entry children absent
  · by_cases localNode : (view s).localId = (decodedRecord s enr).id
    · exact local_avoiding_saved_witness entry children missing localNode
    · cases found : findIndex s enr with
      | none =>
        cases admit : fits (view s) (expectedEndpoint s) (selectedBucket s enr) 0 with
        | false => exact new_denied_avoiding_saved_witness entry children missing localNode found admit
        | true =>
          cases pick : chosenSlot s (selectedBucket s enr) with
          | none => exact no_slot_avoiding_saved_witness entry children missing localNode found admit pick
          | some i => exact new_install_avoiding_saved_witness entry children missing localNode found admit pick
      | some i =>
        by_cases fresh : ((view s).slots i).sequence.toNat < enr.seq.toNat
        · cases allowed : knownPermitted s i with
          | false => exact known_denied_avoiding_saved_witness entry children missing localNode found fresh allowed
          | true => exact known_refresh_avoiding_saved_witness entry children missing localNode found fresh allowed
        · exact stale_avoiding_saved_witness entry children missing localNode found (by omega)

/-- Every actual native retirement, including every linked-child instruction,
keeps SP between the declared stack-loan bounds. -/
theorem completed_frame_retires {s t : State} {events : List Event}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events) :
    InvariantRetires s.pc (continuation s) (FrameSP s) events.length s t :=
  avoiding_saved_witness_suffices entry children (avoiding_saved_witness entry children) t events complete

theorem native_prefix_stack_bounds {s u : State} {n : Nat}
    (entry : Entry s enr) (children : CheckedChildren)
    (segment : RetiresUntil (program s.pc) (fun st => st.pc = continuation s) n s u) :
    (stack s).base.toNat ≤ u.sp.toNat ∧ u.sp.toNat ≤ s.sp.toNat := by
  obtain ⟨t,events,executed⟩ := execute entry children
  have bound := native_prefix_budget_from_trace entry children executed.completed n u segment
  exact frame_sp_bounds entry ((completed_frame_retires entry children executed.completed).prefix_invariant segment bound)

end Discv5.NodeAdd.ARM64
