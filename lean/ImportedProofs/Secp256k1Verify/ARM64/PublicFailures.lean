import ImportedProofs.Secp256k1Verify.ARM64.Public

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (fixedRegisters paired_flow)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem publication_trace {s t u v : State} {a b : List InstructionObservation}
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (dst : s.readReg64 .x22 = t.readReg64 .x22)
    (left : PublishedTrace s u a) (right : PublishedTrace t v b)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (last : u.pc = v.pc) : a = b := by
  obtain ⟨wa, ga, rfl, rfl⟩ := left
  obtain ⟨wb, gb, rfl, rfl⟩ := right
  have ra := publish_effect s wa
  have rb := publish_effect t wb
  have start : PublicRegisters [22#5] s t := by
    refine ⟨pc, stack, ?_⟩
    intro r member
    obtain rfl := List.mem_singleton.mp member
    exact dst
  let flow := fixedRegisters [22#5] publish
  have front := (paired_flow flow start (fun h => by cases h) (by decide +kernel)
    (ra.live.trans liveS) (rb.live.trans liveT)).1
  change decodedEvents publish s = decodedEvents publish t at front
  have next := ra.pc.trans ((congrArg (· + 8#64) pc).trans rb.pc.symm)
  have sp := ra.stack.trans (stack.trans rb.stack.symm)
  rw [front, exit_events next sp ga gb last]

private theorem WrapperPublic.failedPhase {s t u v : State} (same : WrapperPublic s t)
    {phase : State → State → List InstructionObservation → Prop} {a b : List InstructionObservation}
    (trace : ∀ {p q : State} {aa bb : List InstructionObservation},
      phase s p aa → phase t q bb → p.pc = q.pc → aa = bb)
    (left : ∃ before front tail, phase s before front ∧ before.pc = s.pc + 0x2f8#64 ∧
      before.sp = s.sp - 928#64 ∧ before.status = .Running ∧ before.readReg64 .x22 = s.readReg64 .x3 ∧
      PublishedTrace before u tail ∧ a = front ++ tail)
    (right : ∃ before front tail, phase t before front ∧ before.pc = t.pc + 0x2f8#64 ∧
      before.sp = t.sp - 928#64 ∧ before.status = .Running ∧ before.readReg64 .x22 = t.readReg64 .x3 ∧
      PublishedTrace before v tail ∧ b = front ++ tail)
    (last : u.pc = v.pc) : a = b := by
  obtain ⟨p, ap, atail, pathA, pcA, spA, la, dstA, doneA, rfl⟩ := left
  obtain ⟨q, bp, btail, pathB, pcB, spB, lb, dstB, doneB, rfl⟩ := right
  have pc : p.pc = q.pc := by rw [pcA, pcB, same.pc]
  have sp : p.sp = q.sp := by rw [spA, spB, same.sp]
  exact congrArg₂ List.append (trace pathA pathB pc)
    (publication_trace pc sp (dstA.trans (same.destination.trans dstB.symm)) doneA doneB la lb last)

theorem WrapperPublic.failedSignatureSerial {s t : State} (same : WrapperPublic s t)
    (hs : Entry s) (ht : Entry t) {point : Secp256k1LiftX.ProjectivePoint}
    (key : Secp256k1LiftX.liftX (inputTag s) (inputX s) = some point)
    (bad : signatureAllowed (inputR s) (inputS s) = false) :
    ∃ events u v,
      LinkedExecution (images s.pc) s events u ∧ LinkedExecution (images t.pc) t events v ∧
      u.pc = s.readReg64 .lr ∧ v.pc = t.readReg64 .lr := by
  have keyT : Secp256k1LiftX.liftX (inputTag t) (inputX t) = some point := by
    rwa [← same.tag, ← same.coordinate]
  by_cases zr : inputR s = 0
  · obtain ⟨a, u, ra, _, retA, _, _, _, _, _, _, ta⟩ := hs.reject_zero_r key zr
    obtain ⟨b, v, rb, _, retB, _, _, _, _, _, _, tb⟩ := ht.reject_zero_r keyT (same.r.symm.trans zr)
    have eq := same.failedPhase (same.zero_r_trace hs ht) ta tb (retA.trans (same.link.trans retB.symm))
    exact ⟨a, u, v, ra, eq.symm ▸ rb, retA, retB⟩
  by_cases hr : order ≤ inputR s
  · obtain ⟨a, u, ra, _, retA, _, _, _, _, _, _, ta⟩ := hs.reject_range_r key hr
    obtain ⟨b, v, rb, _, retB, _, _, _, _, _, _, tb⟩ := ht.reject_range_r keyT (same.r ▸ hr)
    have eq := same.failedPhase (same.range_r_trace hs ht) ta tb (retA.trans (same.link.trans retB.symm))
    exact ⟨a, u, v, ra, eq.symm ▸ rb, retA, retB⟩
  have posR : 0 < inputR s := Nat.pos_of_ne_zero zr
  have ltR : inputR s < order := Nat.lt_of_not_ge hr
  by_cases zs : inputS s = 0
  · obtain ⟨a, u, ra, _, retA, _, _, _, _, _, _, ta⟩ := hs.reject_zero_s key posR ltR zs
    obtain ⟨b, v, rb, _, retB, _, _, _, _, _, _, tb⟩ :=
      ht.reject_zero_s keyT (same.r ▸ posR) (same.r ▸ ltR) (same.sValue.symm.trans zs)
    have eq := same.failedPhase (same.zero_s_trace hs ht) ta tb (retA.trans (same.link.trans retB.symm))
    exact ⟨a, u, v, ra, eq.symm ▸ rb, retA, retB⟩
  have gtS : halfOrder < inputS s := by
    by_contra! le
    have bound : halfOrder < order := by decide +kernel
    have allowed := (signatureAllowed_iff _ _).mpr ⟨posR, ltR, Nat.pos_of_ne_zero zs, le.trans_lt bound, le⟩
    rw [bad] at allowed
    contradiction
  obtain ⟨a, u, ra, _, retA, _, _, _, _, _, _, ta⟩ := hs.reject_range_s key posR ltR gtS
  obtain ⟨b, v, rb, _, retB, _, _, _, _, _, _, tb⟩ :=
    ht.reject_range_s keyT (same.r ▸ posR) (same.r ▸ ltR) (same.sValue ▸ gtS)
  have eq := same.failedPhase (same.range_s_trace hs ht) ta tb (retA.trans (same.link.trans retB.symm))
  exact ⟨a, u, v, ra, eq.symm ▸ rb, retA, retB⟩

theorem WrapperPublic.scheduled_failed_signature_trace {s t : State} (same : WrapperPublic s t)
    (hs : Entry s) (ht : Entry t) {point : Secp256k1LiftX.ProjectivePoint}
    (key : Secp256k1LiftX.liftX (inputTag s) (inputX s) = some point)
    (bad : signatureAllowed (inputR s) (inputS s) = false)
    {ea : BorrowEnvironment (scope s) (fun _ => True)} {eb : BorrowEnvironment (scope t) (fun _ => True)}
    {i j : Nat} {u v : State} {a b : List InstructionObservation}
    (left : LinkedSchedule (images s.pc) ea i s a u) (right : LinkedSchedule (images t.pc) eb j t b v)
    (retU : u.pc = s.readReg64 .lr) (retV : v.pc = t.readReg64 .lr) : a = b := by
  obtain ⟨trace, _, _, ra, rb, fa, fb⟩ := same.scoped.failedSignatureSerial hs.admitView ht.admitView key bad
  obtain ⟨_, scheduleA, aEnd⟩ := scheduleOnView hs ra ea i fa
  obtain ⟨_, scheduleB, bEnd⟩ := scheduleOnView ht rb eb j fb
  exact (first_return_unique left scheduleA retU aEnd hs.continuationUnfetched).1.trans
    (first_return_unique right scheduleB retV bEnd ht.continuationUnfetched).1.symm

end Discv5.Imported.Secp256k1Verify.ARM64
