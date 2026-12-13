import Proofs.Discv5ShellReceiveARM64WindowsSuccess
import Proofs.Discv5ShellNowARM64SystemReplay
import Proofs.Discv5ShellEndpointARM64Fetch

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellNow.ARM64.System (Completion)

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

private theorem region_offset {r : Region} {a : Address} (inside : r.Contains a) :
    ∃ k < r.size, a = r.base + BitVec.ofNat 64 k := by
  change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size at inside
  refine ⟨a.toNat - r.base.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have fit := a.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.toNat - r.base.toNat < 2^64)]
  have sum : r.base.toNat + (a.toNat - r.base.toNat) = a.toNat := by omega
  rw [sum, Nat.mod_eq_of_lt fit]

private theorem code_offset {base a : Address} (inCode : InCode base a) :
    ∃ off : Nat, off < 4096 ∧ a = base + BitVec.ofNat 64 off := by
  obtain ⟨r, listed, inside⟩ := inCode
  obtain ⟨k, fit, atAddr⟩ := region_offset inside
  simp only [codeRegions, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · change k < body.length at fit
    have len : body.length < 4096 := by decide
    exact ⟨k, by omega, atAddr⟩
  · change k < 12 at fit
    refine ⟨0xc00 + k, by omega, ?_⟩
    rw [atAddr]
    change base + 0xc00#64 + BitVec.ofNat 64 k = _
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  · change k < 12 at fit
    refine ⟨0xc0c + k, by omega, ?_⟩
    rw [atAddr]
    change base + 0xc0c#64 + BitVec.ofNat 64 k = _
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  · change k < 12 at fit
    refine ⟨0xbd0 + k, by omega, ?_⟩
    rw [atAddr]
    change base + 0xbd0#64 + BitVec.ofNat 64 k = _
    rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem instruction_child {base a : Address} (inside : InCode base a)
    {off : Nat} (gap : 0 < off ∧ off < 4096) : a ≠ base - BitVec.ofNat 64 off := by
  intro hit
  obtain ⟨n, fit, eq⟩ := code_offset inside
  rw [eq, BitVec.sub_eq_add_neg] at hit
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp hit)
  rw [BitVec.toNat_ofNat, BitVec.toNat_neg, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.mod_eq_of_lt (by omega : off < 2^64)] at same
  omega

private theorem instruction_api {api table socket deadline owner a}
    (entry : Entry api table socket deadline owner) (inCode : InCode owner.pc a)
    (binding : a ∈ [api.clock, api.poll, api.receive, api.error]) : False := by
  obtain ⟨r, listed, inside⟩ := inCode
  exact entry.apiApart a binding |>.2 r (by simp [linkedCode, listed]) inside

private theorem child_start (owner : State) :
    (∃ r ∈ linkedCode owner, r.Contains (clockPC owner.pc)) ∧
    (∃ r ∈ linkedCode owner, r.Contains (endpointPC owner.pc)) := by
  let clock := Discv5.ShellNow.ARM64.System.mainRegion .windows (clockState owner)
  let endpoint : Region := ⟨endpointPC owner.pc, (Discv5.ShellEndpoint.ARM64.image .windows).length⟩
  have clockLinked : clock ∈ linkedCode owner := by simp [linkedCode, clock]
  have endpointLinked : endpoint ∈ linkedCode owner := by simp [linkedCode, endpoint]
  have start (r : Region) (nonempty : 0 < r.size) : r.Contains r.base := by
    change r.base.toNat ≤ r.base.toNat ∧ r.base.toNat < r.base.toNat + r.size
    omega
  exact ⟨⟨clock, clockLinked, start clock (by change 0 < (Discv5.ShellNow.ARM64.System.image .windows).length; decide)⟩,
    ⟨endpoint, endpointLinked, start endpoint (by change 0 < (Discv5.ShellEndpoint.ARM64.image .windows).length; decide)⟩⟩

private theorem child_not_return {api table socket deadline owner a}
    (entry : Entry api table socket deadline owner)
    (child : ∃ r ∈ linkedCode owner, r.Contains a) : a ≠ resume owner := by
  obtain ⟨r, linked, inside⟩ := child
  intro eq
  exact entry.resumeOutside r linked (eq ▸ inside)

private theorem child_not_api {api table socket deadline owner a}
    (entry : Entry api table socket deadline owner)
    (child : ∃ r ∈ linkedCode owner, r.Contains a)
    (binding : a ∈ [api.clock, api.poll, api.receive, api.error]) : False := by
  obtain ⟨r, linked, inside⟩ := child
  exact entry.apiApart a binding |>.2 r (by simp [linked]) inside

private theorem clock_not_endpoint (base : Address) : clockPC base ≠ endpointPC base := by
  intro eq
  change base - 0x330#64 = base - 0x3c0#64 at eq
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg] at eq
  exact (by decide : -(0x330#64) ≠ -(0x3c0#64)) ((BitVec.add_right_inj base).mp eq)


theorem Replay.extend {api table socket deadline owner s t u old middle final trace other effects actual rest}
    (entry : Entry api table socket deadline owner)
    (left : Replay api owner socket s old trace effects t middle)
    (right : Replay api owner socket s old other actual u final)
    (inputs : actual.map Effect.input = effects.map Effect.input ++ rest)
    (returned : u.pc = resume owner) :
    ∃ suffix remaining, other = trace ++ suffix ∧ actual = effects ++ remaining ∧
      remaining.map Effect.input = rest ∧ Replay api owner socket t middle suffix remaining u final := by
  obtain ⟨clockRegion, endpointRegion⟩ := child_start owner
  have pollNErecv : api.poll ≠ api.receive := by
    have h := entry.apiDistinct
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at h
    exact fun eq => h.2.1 (.inl eq)
  induction left generalizing u other actual with
  | done => exact ⟨other, actual, rfl, rfl, inputs, right⟩
  | instruction instr running inside location fetched encoded loan tail ih =>
    cases right with
    | done => exact False.elim (inside returned)
    | instruction _ _ _ location₂ fetched₂ _ _ tail₂ =>
      rw [fetched] at fetched₂
      cases Option.some.inj fetched₂
      obtain ⟨suffix, remaining, restTrace, restEffects, restInputs, replay⟩ := ih tail₂ inputs returned
      exact ⟨suffix, remaining, by rw [restTrace]; rfl, restEffects, restInputs, replay⟩
    | clock completion₂ there _ _ _ run₂ tail₂ =>
      exact False.elim (instruction_child location (off := 0x330) (by decide) there)
    | endpoint there _ _ _ _ run₂ tail₂ =>
      exact False.elim (instruction_child location (off := 0x3c0) (by decide) there)
    | poll registers₂ completion₂ _ there _ _ _ _ tail₂ =>
      exact False.elim (instruction_api entry location (by rw [there]; simp))
    | receive registers₂ completion₂ _ there _ _ _ _ _ tail₂ =>
      exact False.elim (instruction_api entry location (by rw [there]; simp))
    | lastError registers₂ _ _ _ there _ _ tail₂ =>
      exact False.elim (instruction_api entry location (by rw [there]; simp))
  | clock completion here link stack checked run tail ih =>
    cases right with
    | done => exact False.elim (child_not_return entry clockRegion (here.symm.trans returned))
    | instruction _ _ _ location₂ => exact False.elim (instruction_child location₂ (off := 0x330) (by decide) here)
    | clock completion₂ there _ _ _ run₂ tail₂ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.input] at inputs
      obtain ⟨same, inputs⟩ := inputs
      cases Input.clock.inj same
      obtain ⟨rfl, rfl⟩ := run.unique run₂
      obtain ⟨suffix, remaining, restTrace, restEffects, restInputs, replay⟩ := ih tail₂ inputs returned
      exact ⟨suffix, remaining, by rw [restTrace, List.append_assoc], by rw [restEffects]; rfl, restInputs, replay⟩
    | endpoint there _ _ _ _ run₂ tail₂ => exact False.elim (clock_not_endpoint _ (here.symm.trans there))
    | poll registers₂ completion₂ _ there _ _ _ _ tail₂ =>
      exact False.elim (child_not_api entry clockRegion (by rw [← here, there]; simp))
    | receive registers₂ completion₂ _ there _ _ _ _ _ tail₂ =>
      exact False.elim (child_not_api entry clockRegion (by rw [← here, there]; simp))
    | lastError registers₂ _ _ _ there _ _ tail₂ =>
      exact False.elim (child_not_api entry clockRegion (by rw [← here, there]; simp))
  | endpoint here link checked source target run tail ih =>
    cases right with
    | done => exact False.elim (child_not_return entry endpointRegion (here.symm.trans returned))
    | instruction _ _ _ location₂ => exact False.elim (instruction_child location₂ (off := 0x3c0) (by decide) here)
    | clock completion₂ there _ _ _ run₂ tail₂ => exact False.elim (clock_not_endpoint _ (there.symm.trans here))
    | endpoint there _ _ _ _ run₂ tail₂ =>
      obtain ⟨rfl, rfl⟩ := run.unique run₂
      obtain ⟨suffix, remaining, restTrace, restEffects, restInputs, replay⟩ := ih tail₂ inputs returned
      exact ⟨suffix, remaining, by rw [restTrace, List.append_assoc], restEffects, restInputs, replay⟩
    | poll registers₂ completion₂ _ there _ _ _ _ tail₂ =>
      exact False.elim (child_not_api entry endpointRegion (by rw [← here, there]; simp))
    | receive registers₂ completion₂ _ there _ _ _ _ _ tail₂ =>
      exact False.elim (child_not_api entry endpointRegion (by rw [← here, there]; simp))
    | lastError registers₂ _ _ _ there _ _ tail₂ =>
      exact False.elim (child_not_api entry endpointRegion (by rw [← here, there]; simp))
  | poll registers completion running here link stack args loan tail ih =>
    cases right with
    | done => exact False.elim ((entry.apiApart _ (by simp : api.poll ∈ [api.clock, api.poll, api.receive, api.error])).1 (here.symm.trans returned))
    | instruction _ _ _ location₂ => exact False.elim (instruction_api entry location₂ (by rw [here]; simp))
    | clock completion₂ there _ _ _ run₂ tail₂ =>
      exact False.elim (child_not_api entry clockRegion (by rw [← there, here]; simp))
    | endpoint there _ _ _ _ run₂ tail₂ =>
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
    | instruction _ _ _ location₂ => exact False.elim (instruction_api entry location₂ (by rw [here]; simp))
    | clock completion₂ there _ _ _ run₂ tail₂ =>
      exact False.elim (child_not_api entry clockRegion (by rw [← there, here]; simp))
    | endpoint there _ _ _ _ run₂ tail₂ =>
      exact False.elim (child_not_api entry endpointRegion (by rw [← there, here]; simp))
    | poll registers₂ completion₂ _ there _ _ _ _ tail₂ => exact False.elim (pollNErecv (there.symm.trans here))
    | receive registers₂ completion₂ _ there _ _ _ _ _ tail₂ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.input] at inputs
      obtain ⟨same, inputs⟩ := inputs
      obtain ⟨rfl, rfl⟩ := Input.receive.inj same
      obtain ⟨suffix, remaining, restTrace, restEffects, restInputs, replay⟩ := ih tail₂ inputs returned
      exact ⟨suffix, remaining, by rw [restTrace]; rfl, by rw [restEffects]; rfl, restInputs, replay⟩
  | lastError registers error valid running here link stack tail ih =>
    cases right with
    | done => exact False.elim ((entry.apiApart _ (by simp : api.error ∈ [api.clock, api.poll, api.receive, api.error])).1 (here.symm.trans returned))
    | instruction _ _ _ location₂ => exact False.elim (instruction_api entry location₂ (by rw [here]; simp))
    | clock completion₂ there _ _ _ run₂ tail₂ =>
      exact False.elim (child_not_api entry clockRegion (by rw [← there, here]; simp))
    | endpoint there _ _ _ _ run₂ tail₂ =>
      exact False.elim (child_not_api entry endpointRegion (by rw [← there, here]; simp))
    | lastError registers₂ _ _ _ there _ _ tail₂ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.input] at inputs
      obtain ⟨same, inputs⟩ := inputs
      obtain ⟨_, rfl⟩ := Input.lastError.inj same
      obtain ⟨suffix, remaining, restTrace, restEffects, restInputs, replay⟩ := ih tail₂ inputs returned
      exact ⟨suffix, remaining, by rw [restTrace]; rfl, by rw [restEffects]; rfl, restInputs, replay⟩

theorem Replay.returned_only {api table socket deadline owner s t old final trace effects}
    (entry : Entry api table socket deadline owner)
    (run : Replay api owner socket s old trace effects t final) (returned : s.pc = resume owner) :
    t = s ∧ trace = [] ∧ effects = [] ∧ final = old := by
  obtain ⟨clockRegion, endpointRegion⟩ := child_start owner
  cases run with
  | done => exact ⟨rfl, rfl, rfl, rfl⟩
  | instruction _ _ inside => exact False.elim (inside returned)
  | clock _ here => exact False.elim (child_not_return entry clockRegion (here.symm.trans returned))
  | endpoint here => exact False.elim (child_not_return entry endpointRegion (here.symm.trans returned))
  | poll _ _ _ here => exact False.elim ((entry.apiApart _ (by simp)).1 (here.symm.trans returned))
  | receive _ _ _ here => exact False.elim ((entry.apiApart _ (by simp)).1 (here.symm.trans returned))
  | lastError _ _ _ _ here => exact False.elim ((entry.apiApart _ (by simp)).1 (here.symm.trans returned))

theorem Replay.finished_unique {api table socket deadline owner s t u old middle final trace other effects actual}
    (entry : Entry api table socket deadline owner)
    (left : Replay api owner socket s old trace effects t middle) (leftReturn : t.pc = resume owner)
    (right : Replay api owner socket s old other actual u final) (rightReturn : u.pc = resume owner)
    (inputs : actual.map Effect.input = effects.map Effect.input) :
    u = t ∧ other = trace ∧ actual = effects ∧ final = middle := by
  obtain ⟨_, _, observations, receipts, _, tail⟩ :=
    left.extend (rest := []) entry right (by simpa only [List.append_nil] using inputs) rightReturn
  obtain ⟨rfl, rfl, rfl, rfl⟩ := tail.returned_only entry leftReturn
  exact ⟨rfl, by simpa only [List.append_nil] using observations,
    by simpa only [List.append_nil] using receipts, rfl⟩

end Discv5.ShellReceive.ARM64.Windows
