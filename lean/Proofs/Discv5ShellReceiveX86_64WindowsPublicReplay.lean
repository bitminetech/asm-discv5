import Proofs.Discv5ShellReceiveX86_64WindowsEndpointPublic

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellReceive.X86_64.Linux (erase erase_eq_nonmemory eraseMemory_readN)
open Discv5.ShellNow.X86_64.Windows (Completion)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

inductive PublicEffects {socket : Socket} : List (Effect socket) → List (Effect socket) → Prop
  | nil : PublicEffects [] []
  | clock (c : Completion) (tail : PublicEffects as bs) : PublicEffects (.clock c :: as) (.clock c :: bs)
  | poll (c : PollCompletion) (regs : Completion) (tail : PublicEffects as bs) :
      PublicEffects (.poll a c regs :: as) (.poll b c regs :: bs)
  | receive (regs : Completion) {c d : ReceiveCompletion socket}
      (status : c.status = d.status) (last : c.lastError = d.lastError)
      (packet : c.publicPayloadOffsets = d.publicPayloadOffsets)
      (sender : c.senderPatches = d.senderPatches) (length : c.senderLength = d.senderLength)
      (tail : PublicEffects as bs) :
      PublicEffects (.receive a c regs :: as) (.receive b d regs :: bs)
  | lastError (e : UInt32) (regs : Completion) (tail : PublicEffects as bs) :
      PublicEffects (.lastError e regs :: as) (.lastError e regs :: bs)

def ReceiveInto {socket : Socket} (owner : Cpu) (effects : List (Effect socket)) : Prop :=
  ∀ a c r, Effect.receive a c r ∈ effects →
    ∀ i < packetCapacity, (event owner).Contains (a.payload + BitVec.ofNat 64 i)

private theorem view_rip {h : Val → Bool} {s t : Cpu} (same : erase h s = erase h t) :
    s.rip = t.rip := (show (erase h s).rip = (erase h t).rip from congrArg Cpu.rip same)

private theorem view_resume {h : Val → Bool} {s t : Cpu} (same : erase h s = erase h t)
    (visible : ∀ i < 8, h (s.regs.rsp + BitVec.ofNat 64 i) = false) : resume s = resume t := by
  have mem := congrArg Cpu.mem same
  rw [erase_eq_nonmemory same]
  exact eraseMemory_readN _ _ _ mem _ 8 visible

theorem Replay.public {g api table socket deadline owner owner₂ s t u v old final final₂ trace effects trace₂ effects₂}
    (entry : Entry g api table socket deadline owner)
    (entry₂ : Entry g api table socket deadline owner₂)
    (ownerSame : erase (hidden owner) owner = erase (hidden owner) owner₂)
    (left : Replay g api owner socket s old trace effects t final)
    (right : Replay g api owner₂ socket u old trace₂ effects₂ v final₂)
    (same : erase (hidden owner) s = erase (hidden owner) u) (effectsSame : PublicEffects effects effects₂)
    (payload : ReceiveInto owner effects)
    (returnedLeft : t.rip = resume owner) (returnedRight : v.rip = resume owner₂) :
    trace = trace₂ ∧ erase (hidden owner) t = erase (hidden owner) v := by
  obtain ⟨clockRegion, endpointRegion⟩ := child_start owner
  have baseEq := view_rip ownerSame
  have ownerRead : Reads g owner owner.regs.rsp 8 := by
    have valid := entry.regionsValid (returnWord owner) (by simp [stableData])
    have covers : ∀ i < 8, (returnWord owner).Contains (owner.regs.rsp + BitVec.ofNat 64 i) :=
      fun i fit => Discv5.Bucket.X86_64.offset_in valid fit
    exact ⟨fun i fit => ⟨returnWord owner, by simp [ownerReads], covers i fit⟩,
      fun i fit => entry.reads _ (by simp [stableData]) _ (covers i fit)⟩
  have linkEq := view_resume ownerSame (read_visible entry ownerRead)
  have pollNErecv : api.poll ≠ api.receive := by
    have h := entry.apiDistinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h
    exact fun eq => h.2.1 (.inl eq)
  induction left generalizing u v trace₂ effects₂ with
  | done =>
    obtain ⟨rfl, rfl, _, _⟩ := right.returned_only entry₂ ((view_rip same).symm.trans (returnedLeft.trans linkEq))
    exact ⟨rfl, same⟩
  | instruction site instr running inside pc fetched decoded loan tail ih =>
    cases right with
    | done => exact False.elim (inside ((view_rip same).trans (returnedRight.trans linkEq.symm)))
    | instruction site₂ _ _ _ pc₂ _ decoded₂ _ tail₂ =>
      have pos := pc.symm.trans ((view_rip same).trans pc₂)
      rw [← baseEq] at pos
      cases site_unique pos
      rw [decoded] at decoded₂
      cases Option.some.inj decoded₂
      have replace := erase_eq_nonmemory same
      obtain ⟨obs, next⟩ := instruction_public site _ instr (hidden owner) _
        (congrArg Cpu.mem same).symm decoded running (fun p n read => read_visible entry (loan.1 p n read))
      rw [← replace] at obs next
      obtain ⟨rest, finalView⟩ := ih tail₂ next.symm effectsSame payload returnedLeft returnedRight
      exact ⟨by rw [obs, rest], finalView⟩
    | clock _ there => exact False.elim (instruction_child site owner.rip (off := 0x340) (by decide)
        (pc.symm.trans ((view_rip same).trans (there.trans (congrArg clockPC baseEq).symm))))
    | endpoint there => exact False.elim (instruction_child site owner.rip (off := 0x3c0) (by decide)
        (pc.symm.trans ((view_rip same).trans (there.trans (congrArg endpointPC baseEq).symm))))
    | poll _ _ _ there => exact False.elim (instruction_api entry site (by rw [← pc, view_rip same, there]; simp))
    | receive _ _ _ there => exact False.elim (instruction_api entry site (by rw [← pc, view_rip same, there]; simp))
    | lastError _ _ _ _ there => exact False.elim (instruction_api entry site (by rw [← pc, view_rip same, there]; simp))
  | clock completion here link frame checked run tail ih =>
    cases right with
    | done => exact False.elim (child_not_return entry clockRegion
        (here.symm.trans ((view_rip same).trans (returnedRight.trans linkEq.symm))))
    | instruction site₂ _ _ _ pc₂ => exact False.elim (instruction_child site₂ owner₂.rip (off := 0x340) (by decide)
        (pc₂.symm.trans ((view_rip same).symm.trans (here.trans (congrArg clockPC baseEq)))))
    | clock completion₂ there _ _ checked₂ run₂ tail₂ =>
      cases effectsSame with
      | clock _ matched =>
        obtain ⟨obs, next⟩ := clock_public completion same
          (view_resume same (read_visible entry (child_return_read entry frame))) checked checked₂ run run₂
        obtain ⟨rest, finalView⟩ := ih tail₂ next matched
          (fun a c r mem => payload a c r (List.mem_cons_of_mem _ mem)) returnedLeft returnedRight
        exact ⟨by rw [obs, rest], finalView⟩
    | endpoint there => exact False.elim (clock_not_endpoint _
        (here.symm.trans ((view_rip same).trans (there.trans (congrArg endpointPC baseEq).symm))))
    | poll _ _ _ there => exact False.elim (child_not_api entry clockRegion (by rw [← here, view_rip same, there]; simp))
    | receive _ _ _ there => exact False.elim (child_not_api entry clockRegion (by rw [← here, view_rip same, there]; simp))
    | lastError _ _ _ _ there => exact False.elim (child_not_api entry clockRegion (by rw [← here, view_rip same, there]; simp))
  | endpoint here link frame checked source target run tail ih =>
    cases right with
    | done => exact False.elim (child_not_return entry endpointRegion
        (here.symm.trans ((view_rip same).trans (returnedRight.trans linkEq.symm))))
    | instruction site₂ _ _ _ pc₂ => exact False.elim (instruction_child site₂ owner₂.rip (off := 0x3c0) (by decide)
        (pc₂.symm.trans ((view_rip same).symm.trans (here.trans (congrArg endpointPC baseEq)))))
    | clock _ there => exact False.elim (clock_not_endpoint _
        (there.symm.trans ((view_rip same).symm.trans (here.trans (congrArg endpointPC baseEq)))))
    | endpoint there _ _ checked₂ source₂ target₂ run₂ tail₂ =>
      obtain ⟨obs, next⟩ := endpoint_public entry here frame checked source run run₂ same
      obtain ⟨rest, finalView⟩ := ih tail₂ next effectsSame payload returnedLeft returnedRight
      exact ⟨by rw [obs, rest], finalView⟩
    | poll _ _ _ there => exact False.elim (child_not_api entry endpointRegion (by rw [← here, view_rip same, there]; simp))
    | receive _ _ _ there => exact False.elim (child_not_api entry endpointRegion (by rw [← here, view_rip same, there]; simp))
    | lastError _ _ _ _ there => exact False.elim (child_not_api entry endpointRegion (by rw [← here, view_rip same, there]; simp))
  | poll regs c running here link frame args loan tail ih =>
    cases right with
    | done => exact False.elim ((entry.apiApart api.poll (by simp)).1
        (here.symm.trans ((view_rip same).trans (returnedRight.trans linkEq.symm))))
    | instruction site₂ _ _ _ pc₂ => exact False.elim (instruction_api entry₂ site₂
        (by rw [← pc₂, ← view_rip same, here]; simp))
    | clock _ there => exact False.elim (child_not_api entry clockRegion
        (by rw [congrArg clockPC baseEq, ← there, ← view_rip same, here]; simp))
    | endpoint there => exact False.elim (child_not_api entry endpointRegion
        (by rw [congrArg endpointPC baseEq, ← there, ← view_rip same, here]; simp))
    | poll regs₂ c₂ _ there _ _ _ loan₂ tail₂ =>
      cases effectsSame with
      | poll _ _ matched =>
        have next := nativeReturn_public entry loan.1 same (pollMemory_public entry loan same c) regs c.status
        obtain ⟨rest, finalView⟩ := ih tail₂ next matched
          (fun a c r mem => payload a c r (List.mem_cons_of_mem _ mem)) returnedLeft returnedRight
        exact ⟨by rw [view_rip same, pollCall_public entry loan same, rest], finalView⟩
    | receive _ _ _ there => exact False.elim (pollNErecv (here.symm.trans ((view_rip same).trans there)))
  | receive regs c running here link frame args loan sender tail ih =>
    cases right with
    | done => exact False.elim ((entry.apiApart api.receive (by simp)).1
        (here.symm.trans ((view_rip same).trans (returnedRight.trans linkEq.symm))))
    | instruction site₂ _ _ _ pc₂ => exact False.elim (instruction_api entry₂ site₂
        (by rw [← pc₂, ← view_rip same, here]; simp))
    | clock _ there => exact False.elim (child_not_api entry clockRegion
        (by rw [congrArg clockPC baseEq, ← there, ← view_rip same, here]; simp))
    | endpoint there => exact False.elim (child_not_api entry endpointRegion
        (by rw [congrArg endpointPC baseEq, ← there, ← view_rip same, here]; simp))
    | poll _ _ _ there => exact False.elim (pollNErecv (there.symm.trans ((view_rip same).symm.trans here)))
    | receive regs₂ c₂ _ there _ _ _ loan₂ sender₂ tail₂ =>
      cases effectsSame with
      | receive _ status last offsets sender length matched =>
        have memory := receiveMemory_public entry loan same sender length
          (payload (receiveCall _) c regs (by simp))
        have next := nativeReturn_public entry loan.1 same memory regs c.status
        rw [← status] at tail₂
        rw [← last] at tail₂
        obtain ⟨rest, finalView⟩ := ih tail₂ next matched
          (fun a c r mem => payload a c r (List.mem_cons_of_mem _ mem)) returnedLeft returnedRight
        exact ⟨by rw [view_rip same, receiveCall_public entry loan same, offsets, sender, rest], finalView⟩
  | lastError regs e valid running here link frame loan tail ih =>
    cases right with
    | done => exact False.elim ((entry.apiApart api.error (by simp)).1
        (here.symm.trans ((view_rip same).trans (returnedRight.trans linkEq.symm))))
    | instruction site₂ _ _ _ pc₂ => exact False.elim (instruction_api entry₂ site₂
        (by rw [← pc₂, ← view_rip same, here]; simp))
    | clock _ there => exact False.elim (child_not_api entry clockRegion
        (by rw [congrArg clockPC baseEq, ← there, ← view_rip same, here]; simp))
    | endpoint there => exact False.elim (child_not_api entry endpointRegion
        (by rw [congrArg endpointPC baseEq, ← there, ← view_rip same, here]; simp))
    | lastError regs₂ _ _ _ there _ _ _ tail₂ =>
      cases effectsSame with
      | lastError _ _ matched =>
        have next := nativeReturn_public entry loan same (congrArg Cpu.mem same) regs e.toBitVec
        obtain ⟨rest, finalView⟩ := ih tail₂ next matched
          (fun a c r mem => payload a c r (List.mem_cons_of_mem _ mem)) returnedLeft returnedRight
        exact ⟨by rw [view_rip same, rest], finalView⟩

private theorem receive_payload_address {g api table socket deadline owner out other poll recv c first pollRegs recvRegs flags positive extra final}
    (entry : Entry g api table socket deadline owner)
    (run : Replay g api owner socket owner none other
      (.clock first :: .poll poll (.signaled flags positive) pollRegs :: .receive recv c recvRegs :: extra)
      out final)
    (returned : out.rip = resume owner) : recv.payload = (event owner).base + 56 := by
  obtain ⟨last, _, _, trace, _, _, frame, _, live, sp, pc, context, dest, _⟩ :=
    reaches_receive entry first pollRegs flags positive
  obtain ⟨_, enter, _, _, whereAt, _, _, _, _, _, _, _, ptr, _⟩ :=
    receive_enter entry frame live sp context pc
  have payload : (receiveCall (receiveAPIState api owner last)).payload = (event owner).base + 56 := by
    change (receiveAPIState api owner last).regs.rdx = _
    rw [ptr, dest]
  change (receiveAPIState api owner last).rip = api.receive at whereAt
  have before := trace.append enter
  obtain ⟨_, _, _, actual, _, remainder⟩ := before.extend
    (rest := (Effect.receive recv c recvRegs :: extra).map Effect.input) entry run
      (by simp only [List.append_nil, List.map_cons, List.cons_append, Effect.input, List.map_nil, List.nil_append]) returned
  simp only [List.append_nil, List.cons_append, List.cons.injEq, List.nil_append] at actual
  obtain ⟨_, _, rfl⟩ := actual
  cases remainder with
  | instruction site _ _ _ pc =>
    exact False.elim (instruction_api entry site (by rw [← pc, whereAt]; simp))
  | endpoint atEndpoint =>
    exact False.elim (child_not_api entry (child_start owner).2 (by rw [← atEndpoint, whereAt]; simp))
  | receive => exact payload

theorem Exchange.receiveInto {g api table socket deadline owner out trace effects receipts final}
    (entry : Entry g api table socket deadline owner)
    (run : Replay g api owner socket owner none trace effects out final) (returned : out.rip = resume owner)
    (exchange : Exchange socket deadline effects receipts) : ReceiveInto owner effects := by
  have eventValid := entry.regionsValid (event owner) (by simp [ownerWrites])
  have inside (p : Val) (same : p = (event owner).base + 56) :
      ∀ i < packetCapacity, (event owner).Contains (p + BitVec.ofNat 64 i) := by
    intro i fit
    rw [same, BitVec.add_assoc]
    change (event owner).Contains ((event owner).base + (BitVec.ofNat 64 56 + BitVec.ofNat 64 i))
    rw [← BitVec.ofNat_add]
    exact Discv5.Bucket.X86_64.offset_in eventValid (i := 56 + i)
      (by change i < 1280 at fit; change 56 + i < 1336; omega)
  cases exchange with
  | timeout first regs confirmation call _ =>
    unfold ReceiveInto
    split <;> simp
  | pollError => simp [ReceiveInto]
  | receiveSuccess first regs recvRegs poll recv _ _ flags positive c dg success =>
    have addr := receive_payload_address entry run returned
    intro a completion registers member
    simp at member
    rw [member.1]
    exact inside _ addr
  | receiveError first regs recvRegs errorRegs poll recv _ _ flags positive c errno bad =>
    have addr := receive_payload_address entry run returned
    intro a completion registers member
    simp at member
    rw [member.1]
    exact inside _ addr

end Discv5.ShellReceive.X86_64.Windows
