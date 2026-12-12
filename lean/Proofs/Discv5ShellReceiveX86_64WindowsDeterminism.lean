import Proofs.Discv5ShellReceiveX86_64WindowsSuccess
import Proofs.Discv5ShellNowX86_64WindowsDeterminism
import Proofs.Discv5ShellEndpointX86_64Fetch

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellNow.X86_64.Windows (Completion)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

inductive Input (socket : Socket)
  | clock (completion : Completion)
  | poll (completion : PollCompletion) (registers : Completion)
  | receive (completion : ReceiveCompletion socket) (registers : Completion)
  | lastError (value : UInt32) (registers : Completion)

def Effect.input {socket : Socket} : Effect socket → Input socket
  | .clock c => .clock c
  | .poll _ c r => .poll c r
  | .receive _ c r => .receive c r
  | .lastError e r => .lastError e r


private def Site.offset : Site → Val
  | .wrapper index => BitVec.ofNat 64 offsets[index.val]!
  | .pollThunk => 0xd40
  | .receiveThunk => 0xd50
  | .errorThunk => 0xd00

private theorem site_pc (site : Site) (base : Val) : site.pc base = base + site.offset := by
  cases site <;> rfl

private theorem wrapper_offset_injective :
    ∀ i j : Fin chunks.length, (Site.wrapper i).offset = (Site.wrapper j).offset → i = j := by
  decide +kernel

private theorem site_unique {i j : Site} {base : Val} (eq : i.pc base = j.pc base) : i = j := by
  rw [site_pc, site_pc] at eq
  have same := (BitVec.add_right_inj base).mp eq
  cases i <;> cases j <;> try rfl
  · exact congrArg Site.wrapper (wrapper_offset_injective _ _ same)
  all_goals
    exfalso
    first
    | exact (by decide : (0xd40 : Val) ≠ 0xd50) same
    | exact (by decide : (0xd40 : Val) ≠ 0xd00) same
    | exact (by decide : (0xd50 : Val) ≠ 0xd00) same
    | exact (by decide : (0xd50 : Val) ≠ 0xd40) same
    | exact (by decide : (0xd00 : Val) ≠ 0xd40) same
    | exact (by decide : (0xd00 : Val) ≠ 0xd50) same
    | rename_i slot
      have small : ∀ i : Fin chunks.length, (Site.wrapper i).offset.toNat < 0xd00 := by decide +kernel
      have n := congrArg BitVec.toNat same
      have fit := small slot
      first
      | change _ = 0xd40 at n; omega
      | change _ = 0xd50 at n; omega
      | change _ = 0xd00 at n; omega
      | change 0xd40 = _ at n; omega
      | change 0xd50 = _ at n; omega
      | change 0xd00 = _ at n; omega

private theorem instruction_child (site : Site) (base : Val)
    {off : Nat} (gap : 0 < off ∧ off < 4096) : site.pc base ≠ base - BitVec.ofNat 64 off := by
  have small : ∀ i : Fin chunks.length, (Site.wrapper i).offset.toNat < 4096 := by decide +kernel
  have bound : site.offset.toNat < 4096 := by
    cases site with
    | wrapper i => exact small i
    | pollThunk | receiveThunk | errorThunk => decide
  intro hit
  rw [site_pc, BitVec.sub_eq_add_neg] at hit
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp hit)
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64)] at same
  omega

private theorem instruction_api {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (site : Site)
    (binding : site.pc owner.rip ∈ [api.clock, api.poll, api.receive, api.error]) : False := by
  have region (r : Region) (linked : r ∈ linkedCode owner) (address : r.Contains (site.pc owner.rip)) :
      False := entry.apiApart _ binding |>.2 r (by simp [linked]) address
  cases site with
  | wrapper i =>
    let wrapper : Region := ⟨owner.rip, body.length⟩
    have linked : wrapper ∈ linkedCode owner := by simp [wrapper, linkedCode, codeRegions]
    have inside : ∀ i : Fin chunks.length, offsets[i.val]! < body.length := by decide +kernel
    exact region wrapper linked (Discv5.Bucket.X86_64.offset_in
      (entry.regionsValid wrapper (by simp [linked])) (inside i))
  | pollThunk => exact region ⟨pollPC owner.rip, 6⟩ (by simp [linkedCode, codeRegions]) (by
      change (pollPC owner.rip).toNat ≤ _ ∧ (pollPC owner.rip).toNat < (pollPC owner.rip).toNat + 6
      exact ⟨Nat.le_refl _, by omega⟩)
  | receiveThunk => exact region ⟨receivePC owner.rip, 6⟩ (by simp [linkedCode, codeRegions]) (by
      change (receivePC owner.rip).toNat ≤ _ ∧ (receivePC owner.rip).toNat < (receivePC owner.rip).toNat + 6
      exact ⟨Nat.le_refl _, by omega⟩)
  | errorThunk => exact region ⟨errorPC owner.rip, 6⟩ (by simp [linkedCode, codeRegions]) (by
      change (errorPC owner.rip).toNat ≤ _ ∧ (errorPC owner.rip).toNat < (errorPC owner.rip).toNat + 6
      exact ⟨Nat.le_refl _, by omega⟩)

private theorem child_start (owner : Cpu) :
    (∃ r ∈ linkedCode owner, r.Contains (clockPC owner.rip)) ∧
    (∃ r ∈ linkedCode owner, r.Contains (endpointPC owner.rip)) := by
  let clock := Discv5.ShellNow.X86_64.Windows.text (clockPC owner.rip)
  let endpoint : Region := ⟨endpointPC owner.rip, (Discv5.ShellEndpoint.X86_64.image .windows).length⟩
  have clockLinked : clock ∈ linkedCode owner := by simp [linkedCode, clock]
  have endpointLinked : endpoint ∈ linkedCode owner := by simp [linkedCode, endpoint]
  have start (r : Region) (nonempty : 0 < r.size) : r.Contains r.base := by
    change r.base.toNat ≤ r.base.toNat ∧ r.base.toNat < r.base.toNat + r.size
    omega
  exact ⟨⟨clock, clockLinked, start clock (by change 0 < (Discv5.ShellNow.X86_64.Windows.image).length; decide)⟩,
    ⟨endpoint, endpointLinked, start endpoint (by change 0 < (Discv5.ShellEndpoint.X86_64.image .windows).length; decide)⟩⟩

private theorem child_not_return {g api table socket deadline owner a}
    (entry : Entry g api table socket deadline owner)
    (child : ∃ r ∈ linkedCode owner, r.Contains a) : a ≠ resume owner := by
  obtain ⟨r, linked, inside⟩ := child
  intro eq
  exact entry.resumeOutside r linked (eq ▸ inside)

private theorem child_not_api {g api table socket deadline owner a}
    (entry : Entry g api table socket deadline owner)
    (child : ∃ r ∈ linkedCode owner, r.Contains a)
    (binding : a ∈ [api.clock, api.poll, api.receive, api.error]) : False := by
  obtain ⟨r, linked, inside⟩ := child
  exact entry.apiApart a binding |>.2 r (by simp [linked]) inside

private theorem clock_not_endpoint (base : Val) : clockPC base ≠ endpointPC base := by
  intro eq
  change base - 0x340#64 = base - 0x3c0#64 at eq
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg] at eq
  exact (by decide : -(0x340#64) ≠ -(0x3c0#64)) ((BitVec.add_right_inj base).mp eq)


theorem Replay.extend {g api table socket deadline owner s t u old middle final trace other effects actual rest}
    (entry : Entry g api table socket deadline owner)
    (left : Replay g api owner socket s old trace effects t middle)
    (right : Replay g api owner socket s old other actual u final)
    (inputs : actual.map Effect.input = effects.map Effect.input ++ rest)
    (returned : u.rip = resume owner) :
    ∃ suffix remaining, other = trace ++ suffix ∧ actual = effects ++ remaining ∧
      remaining.map Effect.input = rest ∧ Replay g api owner socket t middle suffix remaining u final := by
  obtain ⟨clockRegion, endpointRegion⟩ := child_start owner
  have pollNErecv : api.poll ≠ api.receive := by
    have h := entry.apiDistinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h
    exact fun eq => h.2.1 (.inl eq)
  induction left generalizing u other actual with
  | done => exact ⟨other, actual, rfl, rfl, inputs, right⟩
  | instruction site instr running inside pc fetched decoded loan tail ih =>
    cases right with
    | done => exact False.elim (inside returned)
    | instruction site₂ _ _ _ pc₂ _ decoded₂ _ tail₂ =>
      cases site_unique (pc.symm.trans pc₂)
      rw [decoded] at decoded₂
      cases Option.some.inj decoded₂
      obtain ⟨suffix, remaining, restTrace, restEffects, restInputs, replay⟩ := ih tail₂ inputs returned
      exact ⟨suffix, remaining, by rw [restTrace]; rfl, restEffects, restInputs, replay⟩
    | clock completion₂ there _ _ checked₂ run₂ tail₂ =>
      exact False.elim (instruction_child site owner.rip (off := 0x340) (by decide) (pc.symm.trans there))
    | endpoint there _ _ _ _ _ run₂ tail₂ =>
      exact False.elim (instruction_child site owner.rip (off := 0x3c0) (by decide) (pc.symm.trans there))
    | poll registers₂ completion₂ _ there _ _ _ _ tail₂ =>
      exact False.elim (instruction_api entry site (by rw [← pc, there]; simp))
    | receive registers₂ completion₂ _ there _ _ _ _ _ tail₂ =>
      exact False.elim (instruction_api entry site (by rw [← pc, there]; simp))
    | lastError registers₂ _ _ _ there _ _ _ tail₂ =>
      exact False.elim (instruction_api entry site (by rw [← pc, there]; simp))
  | clock completion here link stack checked run tail ih =>
    cases right with
    | done => exact False.elim (child_not_return entry clockRegion (here.symm.trans returned))
    | instruction site₂ _ _ _ pc₂ => exact False.elim (instruction_child site₂ owner.rip (off := 0x340) (by decide) (pc₂.symm.trans here))
    | clock completion₂ there _ _ checked₂ run₂ tail₂ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.input] at inputs
      obtain ⟨same, inputs⟩ := inputs
      cases Input.clock.inj same
      obtain ⟨states, observations⟩ := Discv5.ShellNow.X86_64.Windows.finished_unique checked completion run
      obtain ⟨states₂, observations₂⟩ := Discv5.ShellNow.X86_64.Windows.finished_unique checked₂ completion run₂
      cases states.trans states₂.symm
      cases observations.trans observations₂.symm
      obtain ⟨suffix, remaining, restTrace, restEffects, restInputs, replay⟩ := ih tail₂ inputs returned
      exact ⟨suffix, remaining, by rw [restTrace, List.append_assoc], by rw [restEffects]; rfl, restInputs, replay⟩
    | endpoint there _ _ _ _ _ run₂ tail₂ => exact False.elim (clock_not_endpoint _ (here.symm.trans there))
    | poll registers₂ completion₂ _ there _ _ _ _ tail₂ =>
      exact False.elim (child_not_api entry clockRegion (by rw [← here, there]; simp))
    | receive registers₂ completion₂ _ there _ _ _ _ _ tail₂ =>
      exact False.elim (child_not_api entry clockRegion (by rw [← here, there]; simp))
    | lastError registers₂ _ _ _ there _ _ _ tail₂ =>
      exact False.elim (child_not_api entry clockRegion (by rw [← here, there]; simp))
  | endpoint here link stack checked source target run tail ih =>
    cases right with
    | done => exact False.elim (child_not_return entry endpointRegion (here.symm.trans returned))
    | instruction site₂ _ _ _ pc₂ => exact False.elim (instruction_child site₂ owner.rip (off := 0x3c0) (by decide) (pc₂.symm.trans here))
    | clock completion₂ there _ _ checked₂ run₂ tail₂ => exact False.elim (clock_not_endpoint _ (there.symm.trans here))
    | endpoint there _ _ _ _ _ run₂ tail₂ =>
      obtain ⟨rfl, rfl⟩ := run.unique run₂
      obtain ⟨suffix, remaining, restTrace, restEffects, restInputs, replay⟩ := ih tail₂ inputs returned
      exact ⟨suffix, remaining, by rw [restTrace, List.append_assoc], restEffects, restInputs, replay⟩
    | poll registers₂ completion₂ _ there _ _ _ _ tail₂ =>
      exact False.elim (child_not_api entry endpointRegion (by rw [← here, there]; simp))
    | receive registers₂ completion₂ _ there _ _ _ _ _ tail₂ =>
      exact False.elim (child_not_api entry endpointRegion (by rw [← here, there]; simp))
    | lastError registers₂ _ _ _ there _ _ _ tail₂ =>
      exact False.elim (child_not_api entry endpointRegion (by rw [← here, there]; simp))
  | poll registers completion running here link stack args loan tail ih =>
    cases right with
    | done => exact False.elim ((entry.apiApart _ (by simp : api.poll ∈ [api.clock, api.poll, api.receive, api.error])).1 (here.symm.trans returned))
    | instruction site₂ _ _ _ pc₂ => exact False.elim (instruction_api entry site₂ (by rw [← pc₂, here]; simp))
    | clock completion₂ there _ _ checked₂ run₂ tail₂ =>
      exact False.elim (child_not_api entry clockRegion (by rw [← there, here]; simp))
    | endpoint there _ _ _ _ _ run₂ tail₂ =>
      exact False.elim (child_not_api entry endpointRegion (by rw [← there, here]; simp))
    | poll registers₂ completion₂ _ there _ _ _ _ tail₂ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.input] at inputs
      obtain ⟨same, inputs⟩ := inputs
      obtain ⟨rfl, rfl⟩ := Input.poll.inj same
      obtain ⟨suffix, remaining, restTrace, restEffects, restInputs, replay⟩ := ih tail₂ inputs returned
      exact ⟨suffix, remaining, by rw [restTrace]; rfl, by rw [restEffects]; rfl, restInputs, replay⟩
    | receive registers₂ completion₂ _ there _ _ _ _ _ tail₂ => exact False.elim (pollNErecv (here.symm.trans there))
  | receive registers completion running here link stack args loan sender tail ih =>
    cases right with
    | done => exact False.elim ((entry.apiApart _ (by simp : api.receive ∈ [api.clock, api.poll, api.receive, api.error])).1 (here.symm.trans returned))
    | instruction site₂ _ _ _ pc₂ => exact False.elim (instruction_api entry site₂ (by rw [← pc₂, here]; simp))
    | clock completion₂ there _ _ checked₂ run₂ tail₂ =>
      exact False.elim (child_not_api entry clockRegion (by rw [← there, here]; simp))
    | endpoint there _ _ _ _ _ run₂ tail₂ =>
      exact False.elim (child_not_api entry endpointRegion (by rw [← there, here]; simp))
    | poll registers₂ completion₂ _ there _ _ _ _ tail₂ => exact False.elim (pollNErecv (there.symm.trans here))
    | receive registers₂ completion₂ _ there _ _ _ _ _ tail₂ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.input] at inputs
      obtain ⟨same, inputs⟩ := inputs
      obtain ⟨rfl, rfl⟩ := Input.receive.inj same
      obtain ⟨suffix, remaining, restTrace, restEffects, restInputs, replay⟩ := ih tail₂ inputs returned
      exact ⟨suffix, remaining, by rw [restTrace]; rfl, by rw [restEffects]; rfl, restInputs, replay⟩
  | lastError registers error valid running here link stack loan tail ih =>
    cases right with
    | done => exact False.elim ((entry.apiApart _ (by simp : api.error ∈ [api.clock, api.poll, api.receive, api.error])).1 (here.symm.trans returned))
    | instruction site₂ _ _ _ pc₂ => exact False.elim (instruction_api entry site₂ (by rw [← pc₂, here]; simp))
    | clock completion₂ there _ _ checked₂ run₂ tail₂ =>
      exact False.elim (child_not_api entry clockRegion (by rw [← there, here]; simp))
    | endpoint there _ _ _ _ _ run₂ tail₂ =>
      exact False.elim (child_not_api entry endpointRegion (by rw [← there, here]; simp))
    | lastError registers₂ _ _ _ there _ _ _ tail₂ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.input] at inputs
      obtain ⟨same, inputs⟩ := inputs
      obtain ⟨_, rfl⟩ := Input.lastError.inj same
      obtain ⟨suffix, remaining, restTrace, restEffects, restInputs, replay⟩ := ih tail₂ inputs returned
      exact ⟨suffix, remaining, by rw [restTrace]; rfl, by rw [restEffects]; rfl, restInputs, replay⟩

theorem Replay.returned_only {g api table socket deadline owner s t old final trace effects}
    (entry : Entry g api table socket deadline owner)
    (run : Replay g api owner socket s old trace effects t final) (returned : s.rip = resume owner) :
    t = s ∧ trace = [] ∧ effects = [] ∧ final = old := by
  obtain ⟨clockRegion, endpointRegion⟩ := child_start owner
  cases run with
  | done => exact ⟨rfl, rfl, rfl, rfl⟩
  | instruction _ _ _ inside => exact False.elim (inside returned)
  | clock _ here => exact False.elim (child_not_return entry clockRegion (here.symm.trans returned))
  | endpoint here => exact False.elim (child_not_return entry endpointRegion (here.symm.trans returned))
  | poll _ _ _ here => exact False.elim ((entry.apiApart _ (by simp)).1 (here.symm.trans returned))
  | receive _ _ _ here => exact False.elim ((entry.apiApart _ (by simp)).1 (here.symm.trans returned))
  | lastError _ _ _ _ here => exact False.elim ((entry.apiApart _ (by simp)).1 (here.symm.trans returned))

theorem Replay.finished_unique {g api table socket deadline owner s t u old middle final trace other effects actual}
    (entry : Entry g api table socket deadline owner)
    (left : Replay g api owner socket s old trace effects t middle) (leftReturn : t.rip = resume owner)
    (right : Replay g api owner socket s old other actual u final) (rightReturn : u.rip = resume owner)
    (inputs : actual.map Effect.input = effects.map Effect.input) :
    u = t ∧ other = trace ∧ actual = effects ∧ final = middle := by
  obtain ⟨_, _, observations, receipts, _, tail⟩ :=
    left.extend (rest := []) entry right (by simpa only [List.append_nil] using inputs) rightReturn
  obtain ⟨rfl, rfl, rfl, rfl⟩ := tail.returned_only entry leftReturn
  exact ⟨rfl, by simpa only [List.append_nil] using observations,
    by simpa only [List.append_nil] using receipts, rfl⟩

end Discv5.ShellReceive.X86_64.Windows
