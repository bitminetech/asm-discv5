import Proofs.Discv5ShellReceiveARM64WindowsChildPublic

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellReceive.ARM64.Linux (PublicView Visible)
open Discv5.ShellNow.ARM64.System (Completion)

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

def ReceiveInto {socket : Socket} (owner : State) (effects : List (Effect socket)) : Prop :=
  ∀ a c r, Effect.receive a c r ∈ effects →
    ∀ i < packetCapacity, (event owner).Contains (a.payload + BitVec.ofNat 64 i)

private theorem child_code_visible {api table socket deadline owner loc}
    (entry : Entry api table socket deadline owner) (atPC : loc = endpointPC owner.pc) :
    Visible (event owner).Contains loc 136 := by
  let code : Region := ⟨endpointPC owner.pc, 136⟩
  have count : (Discv5.ShellEndpoint.ARM64.image .windows).length = 136 := by decide +kernel
  have listed : code ∈ linkedCode owner := by simp [code, linkedCode, count]
  intro i fit privateByte
  rw [atPC] at privateByte
  exact entry.immutable code (by simp [listed]) _ (by simp [ownerWrites]) _
    (Discv5.Bucket.ARM64.offset_in (entry.regionsValid code (by simp [listed])) fit) privateByte

private theorem view_resume {h : Address → Prop} {s t : State} (same : PublicView h s t) :
    resume s = resume t := same.link

theorem Replay.public {api table socket deadline owner owner₂ s t u v old final final₂ trace effects trace₂ effects₂}
    (entry : Entry api table socket deadline owner)
    (entry₂ : Entry api table socket deadline owner₂)
    (ownerSame : PublicView (event owner).Contains owner owner₂)
    (left : Replay api owner socket s old trace effects t final)
    (right : Replay api owner₂ socket u old trace₂ effects₂ v final₂)
    (same : PublicView (event owner).Contains s u) (effectsSame : PublicEffects effects effects₂)
    (payload : ReceiveInto owner effects)
    (returnedLeft : t.pc = resume owner) (returnedRight : v.pc = resume owner₂) :
    trace = trace₂ ∧ PublicView (event owner).Contains t v := by
  obtain ⟨clockRegion, endpointRegion⟩ := child_start owner
  have baseEq := ownerSame.pc
  have linkEq := view_resume ownerSame
  have pollNErecv : api.poll ≠ api.receive := by
    have h := entry.apiDistinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h
    exact fun eq => h.2.1 (.inl eq)
  induction left generalizing u v trace₂ effects₂ with
  | done =>
    obtain ⟨rfl, rfl, _, _⟩ := right.returned_only entry₂ (same.pc.symm.trans (returnedLeft.trans linkEq))
    exact ⟨rfl, same⟩
  | instruction instr running inside location fetched encoded loan tail ih =>
    cases right with
    | done => exact False.elim (inside (same.pc.trans (returnedRight.trans linkEq.symm)))
    | instruction other _ _ _ fetched₂ _ _ tail₂ =>
      have leftFetch := same.2.fetch (program owner.pc) (mapped_visible entry encoded)
      rw [← same.pc] at fetched₂
      rw [baseEq, fetched₂] at leftFetch
      rw [baseEq] at fetched
      rw [fetched] at leftFetch
      cases Option.some.inj leftFetch
      obtain ⟨obs, next⟩ := instruction_public entry encoded loan same
      rw [baseEq] at next
      obtain ⟨rest, finalView⟩ := ih tail₂ next effectsSame payload returnedLeft returnedRight
      exact ⟨by rw [obs, rest], finalView⟩
    | clock _ there => exact False.elim (instruction_child location (off := 0x330) (by decide)
        (same.pc.trans (there.trans (congrArg clockPC baseEq).symm)))
    | endpoint there => exact False.elim (instruction_child location (off := 0x3c0) (by decide)
        (same.pc.trans (there.trans (congrArg endpointPC baseEq).symm)))
    | poll _ _ _ there => exact False.elim (instruction_api entry location (by rw [same.pc, there]; simp))
    | receive _ _ _ there => exact False.elim (instruction_api entry location (by rw [same.pc, there]; simp))
    | lastError _ _ _ _ there => exact False.elim (instruction_api entry location (by rw [same.pc, there]; simp))
  | clock completion here link frame checked run tail ih =>
    cases right with
    | done => exact False.elim (child_not_return entry clockRegion
        (here.symm.trans (same.pc.trans (returnedRight.trans linkEq.symm))))
    | instruction _ _ _ location₂ => exact False.elim (instruction_child location₂ (off := 0x330) (by decide)
        (same.pc.symm.trans (here.trans (congrArg clockPC baseEq))))
    | clock completion₂ there _ _ checked₂ run₂ tail₂ =>
      cases effectsSame with
      | clock _ matched =>
        obtain ⟨obs, next⟩ := clock_public completion checked checked₂ run run₂ same
        obtain ⟨rest, finalView⟩ := ih tail₂ next matched
          (fun a c r mem => payload a c r (List.mem_cons_of_mem _ mem)) returnedLeft returnedRight
        exact ⟨by rw [obs, rest], finalView⟩
    | endpoint there => exact False.elim (clock_not_endpoint _
        (here.symm.trans (same.pc.trans (there.trans (congrArg endpointPC baseEq).symm))))
    | poll _ _ _ there => exact False.elim (child_not_api entry clockRegion (by rw [← here, same.pc, there]; simp))
    | receive _ _ _ there => exact False.elim (child_not_api entry clockRegion (by rw [← here, same.pc, there]; simp))
    | lastError _ _ _ _ there => exact False.elim (child_not_api entry clockRegion (by rw [← here, same.pc, there]; simp))
  | endpoint here link checked source target run tail ih =>
    cases right with
    | done => exact False.elim (child_not_return entry endpointRegion
        (here.symm.trans (same.pc.trans (returnedRight.trans linkEq.symm))))
    | instruction _ _ _ location₂ => exact False.elim (instruction_child location₂ (off := 0x3c0) (by decide)
        (same.pc.symm.trans (here.trans (congrArg endpointPC baseEq))))
    | clock _ there => exact False.elim (clock_not_endpoint _
        (there.symm.trans (same.pc.symm.trans (here.trans (congrArg endpointPC baseEq)))))
    | endpoint there _ checked₂ source₂ target₂ run₂ tail₂ =>
      obtain ⟨obs, next⟩ := endpoint_public checked run run₂ (child_code_visible entry here)
        (read_visible entry source) same
      obtain ⟨rest, finalView⟩ := ih tail₂ next effectsSame payload returnedLeft returnedRight
      exact ⟨by rw [obs, rest], finalView⟩
    | poll _ _ _ there => exact False.elim (child_not_api entry endpointRegion (by rw [← here, same.pc, there]; simp))
    | receive _ _ _ there => exact False.elim (child_not_api entry endpointRegion (by rw [← here, same.pc, there]; simp))
    | lastError _ _ _ _ there => exact False.elim (child_not_api entry endpointRegion (by rw [← here, same.pc, there]; simp))
  | poll regs c running here link frame args loan tail ih =>
    cases right with
    | done => exact False.elim ((entry.apiApart api.poll (by simp)).1
        (here.symm.trans (same.pc.trans (returnedRight.trans linkEq.symm))))
    | instruction _ _ _ location₂ => exact False.elim (instruction_api entry₂ location₂
        (by rw [← same.pc, here]; simp))
    | clock _ there => exact False.elim (child_not_api entry clockRegion
        (by rw [congrArg clockPC baseEq, ← there, ← same.pc, here]; simp))
    | endpoint there => exact False.elim (child_not_api entry endpointRegion
        (by rw [congrArg endpointPC baseEq, ← there, ← same.pc, here]; simp))
    | poll regs₂ c₂ _ there _ _ _ loan₂ tail₂ =>
      cases effectsSame with
      | poll _ _ matched =>
        have next := nativeReturn_public same (pollMemory_public entry loan same c) regs c.status
        obtain ⟨rest, finalView⟩ := ih tail₂ next matched
          (fun a c r mem => payload a c r (List.mem_cons_of_mem _ mem)) returnedLeft returnedRight
        exact ⟨by rw [same.pc, pollCall_public entry loan same, rest], finalView⟩
    | receive _ _ _ there => exact False.elim (pollNErecv (here.symm.trans (same.pc.trans there)))
  | receive regs c running here link frame args loan sender tail ih =>
    cases right with
    | done => exact False.elim ((entry.apiApart api.receive (by simp)).1
        (here.symm.trans (same.pc.trans (returnedRight.trans linkEq.symm))))
    | instruction _ _ _ location₂ => exact False.elim (instruction_api entry₂ location₂
        (by rw [← same.pc, here]; simp))
    | clock _ there => exact False.elim (child_not_api entry clockRegion
        (by rw [congrArg clockPC baseEq, ← there, ← same.pc, here]; simp))
    | endpoint there => exact False.elim (child_not_api entry endpointRegion
        (by rw [congrArg endpointPC baseEq, ← there, ← same.pc, here]; simp))
    | poll _ _ _ there => exact False.elim (pollNErecv (there.symm.trans (same.pc.symm.trans here)))
    | receive regs₂ c₂ _ there _ _ _ loan₂ sender₂ tail₂ =>
      cases effectsSame with
      | receive _ status last offsets sender length matched =>
        have memory := receiveMemory_public entry loan same sender length
          (payload (receiveCall _) c regs (by simp))
        have next := nativeReturn_public same memory regs c.status
        rw [← status] at tail₂
        rw [← last] at tail₂
        obtain ⟨rest, finalView⟩ := ih tail₂ next matched
          (fun a c r mem => payload a c r (List.mem_cons_of_mem _ mem)) returnedLeft returnedRight
        exact ⟨by rw [same.pc, receiveCall_public entry loan same, offsets, sender, rest], finalView⟩
  | lastError regs e valid running here link frame tail ih =>
    cases right with
    | done => exact False.elim ((entry.apiApart api.error (by simp)).1
        (here.symm.trans (same.pc.trans (returnedRight.trans linkEq.symm))))
    | instruction _ _ _ location₂ => exact False.elim (instruction_api entry₂ location₂
        (by rw [← same.pc, here]; simp))
    | clock _ there => exact False.elim (child_not_api entry clockRegion
        (by rw [congrArg clockPC baseEq, ← there, ← same.pc, here]; simp))
    | endpoint there => exact False.elim (child_not_api entry endpointRegion
        (by rw [congrArg endpointPC baseEq, ← there, ← same.pc, here]; simp))
    | lastError regs₂ _ _ _ there _ _ tail₂ =>
      cases effectsSame with
      | lastError _ _ matched =>
        have next := nativeReturn_public same same.2 regs e.toBitVec
        obtain ⟨rest, finalView⟩ := ih tail₂ next matched
          (fun a c r mem => payload a c r (List.mem_cons_of_mem _ mem)) returnedLeft returnedRight
        exact ⟨by rw [same.pc, rest], finalView⟩

private theorem receive_payload_address {api table socket deadline owner out other poll recv c first pollRegs recvRegs flags positive extra final}
    (entry : Entry api table socket deadline owner)
    (run : Replay api owner socket owner none other
      (.clock first :: .poll poll (.signaled flags positive) pollRegs :: .receive recv c recvRegs :: extra)
      out final)
    (returned : out.pc = resume owner) : recv.payload = (event owner).base + 56 := by
  obtain ⟨last, _, _, trace, _, _, frame, _, live, sp, pc, context, dest⟩ :=
    reaches_receive entry first pollRegs flags positive
  obtain ⟨_, enter, _, _, _, _, whereAt, _, _, _, payload, _, _, _⟩ :=
    receive_enter entry frame live sp context pc dest
  have before := trace.append enter
  obtain ⟨_, _, _, actual, _, remainder⟩ := before.extend
    (rest := (Effect.receive recv c recvRegs :: extra).map Effect.input) entry run
      (by simp only [List.append_nil, List.map_cons, List.cons_append, Effect.input, List.map_nil, List.nil_append]) returned
  simp only [List.append_nil, List.cons_append, List.cons.injEq, List.nil_append] at actual
  obtain ⟨_, _, rfl⟩ := actual
  cases remainder with
  | instruction _ _ _ inside =>
    exact False.elim (instruction_api entry inside (by rw [whereAt]; simp))
  | endpoint atEndpoint =>
    exact False.elim (child_not_api entry (child_start owner).2 (by rw [← atEndpoint, whereAt]; simp))
  | receive => exact payload

theorem Exchange.receiveInto {api table socket deadline owner out trace effects receipts final}
    (entry : Entry api table socket deadline owner)
    (run : Replay api owner socket owner none trace effects out final) (returned : out.pc = resume owner)
    (exchange : Exchange socket deadline effects receipts) : ReceiveInto owner effects := by
  have eventValid := entry.regionsValid (event owner) (by simp [ownerWrites])
  have inside (p : Address) (same : p = (event owner).base + 56) :
      ∀ i < packetCapacity, (event owner).Contains (p + BitVec.ofNat 64 i) := by
    intro i fit
    rw [same, BitVec.add_assoc]
    change (event owner).Contains ((event owner).base + (BitVec.ofNat 64 56 + BitVec.ofNat 64 i))
    rw [← BitVec.ofNat_add]
    exact Discv5.Bucket.ARM64.offset_in eventValid (i := 56 + i)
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

end Discv5.ShellReceive.ARM64.Windows
