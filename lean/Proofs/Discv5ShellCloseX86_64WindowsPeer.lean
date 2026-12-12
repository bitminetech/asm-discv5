import Proofs.Discv5ShellCloseX86_64WindowsPeerEval

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.Windows (Context Request Completion)
open Discv5.ShellClose.X86_64.Linux (patchMemory patch_outside)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 7500

private theorem allowedReadOutside {g : Grants} {s : Cpu} {targets : ImportTargets} {e : Observation}
    {a p : Val} {n : Nat} (peer : PeerByte g s a) (grant : Granted g s targets e)
    (reads : e.reads = some (p, n)) : Outside a p n := by
  obtain ⟨r, member, span⟩ := grant.2.1 _ _ reads
  intro i fit same
  exact peer.1 r (List.mem_append_right _ member) (same.symm ▸ (span i fit).1)

private theorem allowedWriteOutside {g : Grants} {s : Cpu} {targets : ImportTargets} {e : Observation}
    {a p : Val} {n : Nat} (peer : PeerByte g s a) (grant : Granted g s targets e)
    (writes : e.writes = some (p, n)) : Outside a p n := by
  obtain ⟨r, member, span⟩ := grant.2.2.1 _ _ writes
  intro i fit same
  exact peer.2.1 r member (same.symm ▸ (span i fit).1)

private theorem patchHome {c : ReturnState} {m : Mem} {sp a : Val} {byte : BitVec 8}
    (outside : ∀ point ∈ c.homeWrites, a ≠ sp + 8 + BitVec.ofNat 64 point.1.val) :
    c.writeHome sp (patchMemory m a byte) = patchMemory (c.writeHome sp m) a byte := by
  unfold ReturnState.writeHome
  generalize c.homeWrites = writes at outside ⊢
  induction writes generalizing m with
  | nil => rfl
  | cons point tail ih =>
    obtain ⟨off, value⟩ := point
    have apart : a ≠ sp + 8 + BitVec.ofNat 64 off.val := outside (off, value) List.mem_cons_self
    have commute : (patchMemory m a byte).write (sp + 8 + BitVec.ofNat 64 off.val) value =
        patchMemory (m.write (sp + 8 + BitVec.ofNat 64 off.val) value) a byte := by
      simp [patchMemory, Mem.write]
      intro eq
      exact False.elim (apart eq.symm)
    simp only [List.foldl_cons]
    rw [commute]
    exact ih (fun point mem => outside point (List.mem_cons_of_mem _ mem))

private theorem patchFinish {c : ReturnState} {u : Cpu} {a : Val} {byte : BitVec 8}
    {request : Request} {g : Grants} {s : Cpu} {targets : ImportTargets}
    (peer : PeerByte g s a) (grant : Granted g s targets (observeAPI c u request)) :
    c.finish (patch u a byte) = patch (c.finish u) a byte := by
  have first := patchRead u a u.regs.rsp byte (allowedReadOutside peer grant rfl)
  have second : c.writeHome u.regs.rsp (patchMemory u.mem a byte) =
      patchMemory (c.writeHome u.regs.rsp u.mem) a byte := by
    apply patchHome
    intro point mem eq
    have footprint := grant.2.2.2 _ (List.mem_map.mpr ⟨point, mem, rfl⟩)
    exact peer.2.1 (frame s) (by simp [allowedWrites]) (eq.symm ▸ footprint.1)
  change (patchMemory u.mem a byte).readSize .q u.regs.rsp = _ at first
  simp only [ReturnState.finish, patch, first, second]

private theorem sameContinuation {g : Grants} {s : Cpu} {a : Val} {byte : BitVec 8}
    {targets : ImportTargets} {c : Context}
    (entry : Entry g targets c s) (peer : PeerByte g s a) :
    continuation (patch s a byte) = continuation s := by
  apply patchRead
  intro i fit same
  have valid := entry.valid (returnSlot s) (by simp)
  exact peer.1 (returnSlot s) (by simp [readRegions])
    (same.symm ▸ region_offset (returnSlot s) valid i fit)

private theorem observedNoRequest (u : Cpu) (i : Instr) : (observe u i).request = none := by
  unfold observe
  split <;> rfl

private theorem observedPC (u : Cpu) (i : Instr) : (observe u i).pc = u.rip := by
  unfold observe
  split <;> rfl

private theorem observedWidth (u : Cpu) (i : Instr) : (observe u i).width = i.len := by
  unfold observe
  split <;> rfl

theorem CertifiedReplay.transport {g : Grants} {s u v : Cpu} {targets : ImportTargets} {c : Context}
    {replies : Replies} {trace : List Observation} {effects : List (Request × Completion)}
    (path : CertifiedReplay s targets replies u trace effects v)
    (entry : Entry g targets c s) (granted : ∀ e ∈ trace, Granted g s targets e)
    {a : Val} (peer : PeerByte g s a) (byte : BitVec 8) :
    Replay (patch s a byte) targets replies (patch u a byte) trace effects (patch v a byte) := by
  have stop := sameContinuation (byte := byte) entry peer
  induction path with
  | nil => exact .nil _
  | @native u t v trace effects site live running apart mapped width fetched retired _ ih =>
    have grant := granted _ List.mem_cons_self
    obtain ⟨sameObs, commutes⟩ := patchStep u site a byte live
      (fun _ _ h => allowedReadOutside peer grant h) (fun _ _ h => allowedWriteOutside peer grant h)
    rw [retired] at commutes
    have exec := grant.1
    rw [observedNoRequest] at exec
    have bytes : readBytes (patch u a byte).mem u.rip site.instruction.len =
        readBytes u.mem u.rip site.instruction.len := by
      obtain ⟨r, member, span⟩ := exec
      unfold readBytes
      apply List.map_congr_left
      intro i used
      have fit : i < (observe u site.instruction).width := by rw [observedWidth]; exact List.mem_range.mp used
      have point := (span i fit).1
      rw [observedPC] at point
      have apart : u.rip + BitVec.ofNat 64 i ≠ a := fun eq =>
        peer.1 r (List.mem_append_left _ member) (eq ▸ point)
      rw [show (patch u a byte).mem.read _ = u.mem.read _ from patch_outside _ _ _ _ apart]
    have fetchedPatched : fetch (patch s a byte) (patch u a byte) = some site.instruction := by
      change (do
        let count ← fetchWidth s u.rip
        let ins ← decode (readBytes (patch u a byte).mem u.rip count)
        if ins.len = count then some ins else none) = _
      unfold fetch at fetched
      rw [width] at fetched ⊢
      change (do
        let ins ← decode (readBytes (patch u a byte).mem u.rip site.instruction.len)
        if ins.len = site.instruction.len then some ins else none) = _
      rw [bytes]
      exact fetched
    rw [← sameObs]
    exact .native _ live (stop.symm ▸ running) apart mapped fetchedPatched commutes
      (ih (fun obs mem => granted obs (List.mem_cons_of_mem _ mem)))
  | @close u v trace effects live pc _ ih =>
    have commutes := patchFinish (byte := byte) peer (granted _ List.mem_cons_self)
    refine @Replay.close (patch s a byte) targets replies (patch u a byte) (patch v a byte)
      trace effects live pc ?_
    rw [commutes]
    exact ih (fun obs mem => granted obs (List.mem_cons_of_mem _ mem))
  | @cleanup u v trace effects live pc _ ih =>
    have commutes := patchFinish (byte := byte) peer (granted _ List.mem_cons_self)
    refine @Replay.cleanup (patch s a byte) targets replies (patch u a byte) (patch v a byte)
      trace effects live pc ?_
    rw [commutes]
    exact ih (fun obs mem => granted obs (List.mem_cons_of_mem _ mem))

private theorem CertifiedReplay.splitAfter {s u mid final : Cpu} {targets : ImportTargets} {replies : Replies}
    {before trace : List Observation} {leftCalls effects : List (Request × Completion)}
    (targetsDistinct : targets.close ≠ targets.cleanup)
    (first : Replay s targets replies u before leftCalls mid)
    (whole : CertifiedReplay s targets replies u trace effects final)
    (enough : before.length ≤ trace.length) :
    ∃ suffix rightCalls,
      CertifiedReplay s targets replies u before leftCalls mid ∧
      CertifiedReplay s targets replies mid suffix rightCalls final ∧
      trace = before ++ suffix ∧ effects = leftCalls ++ rightCalls := by
  induction first generalizing trace effects final with
  | nil => exact ⟨trace, effects, .nil _, whole, rfl, rfl⟩
  | native i live running apart mapped fetched retired _ ih =>
    cases whole with
    | nil => simp at enough
    | native site _ _ _ _ width decoded effect remaining =>
      have same := Option.some.inj (fetched.symm.trans decoded)
      subst i
      cases retired
      cases effect
      obtain ⟨tail, calls, cert, suffix, events, requests⟩ := ih remaining (by simpa using enough)
      exact ⟨tail, calls, .native site live running apart mapped width decoded rfl cert,
        suffix, congrArg (List.cons _) events, requests⟩
    | close _ atAPI _ => exact False.elim (apart.1 atAPI)
    | cleanup _ atAPI _ => exact False.elim (apart.2 atAPI)
  | close live atAPI _ ih =>
    cases whole with
    | nil => simp at enough
    | native _ _ _ apart _ _ _ _ _ => exact False.elim (apart.1 atAPI)
    | close _ _ remaining =>
      obtain ⟨tail, calls, cert, suffix, events, requests⟩ := ih remaining (by simpa using enough)
      exact ⟨tail, calls, .close live atAPI cert, suffix,
        congrArg (List.cons _) events, congrArg (List.cons _) requests⟩
    | cleanup _ other _ => exact False.elim (targetsDistinct (atAPI.symm.trans other))
  | cleanup live atAPI _ ih =>
    cases whole with
    | nil => simp at enough
    | native _ _ _ apart _ _ _ _ _ => exact False.elim (apart.2 atAPI)
    | close _ other _ => exact False.elim (targetsDistinct (other.symm.trans atAPI))
    | cleanup _ _ remaining =>
      obtain ⟨tail, calls, cert, suffix, events, requests⟩ := ih remaining (by simpa using enough)
      exact ⟨tail, calls, .cleanup live atAPI cert, suffix,
        congrArg (List.cons _) events, congrArg (List.cons _) requests⟩

theorem peerByteAtPrefix {g : Grants} {s mid final : Cpu} {targets : ImportTargets} {c : Context} {replies : Replies}
    {before after : List Observation} {leftCalls rightCalls : List (Request × Completion)}
    (entry : Entry g targets c s)
    (first : Replay s targets replies s before leftCalls mid)
    (last : Replay s targets replies mid after rightCalls final)
    (stop : final.rip = continuation s) {a : Address} (peer : PeerByte g s a) (byte : BitVec 8) :
    Replay (patch s a byte) targets replies (patch s a byte) before leftCalls (patch mid a byte) ∧
    Replay (patch s a byte) targets replies (patch mid a byte) after rightCalls (patch final a byte) := by
  have whole := first.append last
  have allGranted := grants entry whole stop
  obtain ⟨expected, out, certified, returned, _, _⟩ := execute (replies := replies) entry
  obtain ⟨traceEq, _, rfl⟩ := certified.erase.uniqueAtContinuation entry.distinct returned.pc whole stop
  obtain ⟨_, _, initial, suffix, _, _⟩ := certified.splitAfter entry.distinct.1 first
    (by rw [traceEq, List.length_append]; omega)
  obtain ⟨rfl, rfl, _⟩ := suffix.erase.uniqueAtContinuation entry.distinct stop last stop
  exact ⟨initial.transport entry (fun obs mem => allGranted obs (List.mem_append_left _ mem)) peer byte,
    suffix.transport entry (fun obs mem => allGranted obs (List.mem_append_right _ mem)) peer byte⟩

theorem peerPreservesContinuation {g : Grants} {s final : Cpu} {targets : ImportTargets}
    {c : Context} {a : Val} {byte : BitVec 8} (entry : Entry g targets c s)
    (peer : PeerByte g s a) (stop : final.rip = continuation s) :
    (patch final a byte).rip = continuation (patch s a byte) :=
  stop.trans (sameContinuation entry peer).symm

end Discv5.ShellClose.X86_64.Windows
