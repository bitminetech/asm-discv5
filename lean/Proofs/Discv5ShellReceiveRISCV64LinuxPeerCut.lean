import Proofs.Discv5ShellReceiveRISCV64LinuxPrefix

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)

set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

theorem PeerPath.cut {place : Placement} {owner s t u : Machine}
    {trace other : List Observation} {effects actual : List Effect} {rest : List NativeInput}
    {right : Replay place owner s other actual u}
    (left : Replay place owner s trace effects t) (cert : PeerPath place owner right)
    (receipts : actual.map Effect.input = effects.map Effect.input ++ rest)
    (returned : u.regs.get? .PC = some (link owner))
    (a : Address) (b : BitVec 8) (peer : Peer place owner a) :
    ∃ (suffix : List Observation) (remaining : List Effect) (tail : Replay place owner t suffix remaining u),
      other = trace ++ suffix ∧ actual = effects ++ remaining ∧ remaining.map Effect.input = rest ∧
      PeerPath place owner tail ∧
      Replay place (patch owner a b) (patch s a b) trace effects (patch t a b) := by
  induction left generalizing u other actual with
  | done =>
    exact ⟨other, actual, right, rfl, rfl, receipts, cert, .done _⟩
  | ordinary i atI ordinary loan step tail ih =>
    cases cert with
    | done => exact (atI.2.2.1 (by simp [pc, returned])).elim
    | @ordinary start next final trace effects j atJ notTrap grant step' later patchHead _ path =>
      cases sameSite atI atJ
      rw [step] at step'
      cases step'
      obtain ⟨suffix, remaining, replay, traceEq, tailEq, receiptEq, tailCert, head⟩ :=
        ih path receipts returned
      exact ⟨suffix, remaining, replay, by rw [traceEq]; rfl, tailEq, receiptEq, tailCert,
        (patchHead a b peer).append head⟩
    | @clock _ _ _ _ _ _ _ atPC => exact (actualNotClock atI atPC).elim
    | @endpoint _ _ _ _ _ _ atPC => exact (actualNotEndpoint atI atPC).elim
    | @poll _ _ _ _ _ _ atJ _ trap => exact (ordinaryNotTrap atI ordinary atJ trap).elim
    | @receive _ _ _ _ _ _ atJ _ trap => exact (ordinaryNotTrap atI ordinary atJ trap).elim
  | clock c childPlace linked atPC live returnPC stack checked child tail ih =>
    cases cert with
    | done => exact (live (by simp [pc, returned])).elim
    | @ordinary _ _ _ _ _ _ atI => exact (actualNotClock atI atPC).elim
    | @endpoint _ _ _ _ _ _ atEndpoint => exact (clockNotEndpoint _ (atPC.symm.trans atEndpoint)).elim
    | @poll _ _ _ _ _ _ atI => exact (actualNotClock atI atPC).elim
    | @receive _ _ _ _ _ _ atI => exact (actualNotClock atI atPC).elim
    | @clock start next final trace effects calls c' atPC' live' returnPC' stack' checked' child' later patchHead _ path =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.input] at receipts
      obtain ⟨head, receipts⟩ := receipts
      cases NativeInput.clock.inj head
      cases linked
      obtain ⟨same, events⟩ := child.1.unique child'.1 child.2 child'.2
      cases same
      cases events
      obtain ⟨suffix, remaining, replay, traceEq, tailEq, receiptEq, tailCert, head⟩ :=
        ih path receipts returned
      obtain ⟨entry, finished, _⟩ := patchHead a b peer
      exact ⟨suffix, remaining, replay, by rw [traceEq, List.append_assoc],
        by rw [tailEq]; rfl, receiptEq, tailCert, .clock _ _ rfl atPC live returnPC stack entry finished head⟩
  | endpoint childPlace linked atPC live returnPC checked source target child tail ih =>
    cases cert with
    | done => exact (live (by simp [pc, returned])).elim
    | @ordinary _ _ _ _ _ _ atI => exact (actualNotEndpoint atI atPC).elim
    | @clock _ _ _ _ _ _ _ atClock => exact (clockNotEndpoint _ (atClock.symm.trans atPC)).elim
    | @poll _ _ _ _ _ _ atI => exact (actualNotEndpoint atI atPC).elim
    | @receive _ _ _ _ _ _ atI => exact (actualNotEndpoint atI atPC).elim
    | @endpoint start next final trace effects calls atPC' live' returnPC' checked' source' target' child' later patchHead _ path =>
      obtain ⟨same, events⟩ := child.1.unique child'.1 child.2 child'.2
      cases same
      cases events
      obtain ⟨suffix, remaining, replay, traceEq, tailEq, receiptEq, tailCert, head⟩ :=
        ih path receipts returned
      obtain ⟨entry, finished, _⟩ := patchHead a b peer
      have src := (readGPRPatch _ a b (r 10)).symm ▸ source
      have dst := (readGPRPatch _ a b (r 11)).symm ▸ target
      exact ⟨suffix, remaining, replay, by rw [traceEq, List.append_assoc],
        tailEq, receiptEq, tailCert, .endpoint _ rfl atPC live returnPC entry src dst finished head⟩
  | poll i atI offset trap grant number prepared c tail ih =>
    cases cert with
    | done => exact (atI.2.2.1 (by simp [pc, returned])).elim
    | @ordinary _ _ _ _ _ _ atJ ordinary => exact (ordinaryNotTrap atJ ordinary atI trap).elim
    | @clock _ _ _ _ _ _ _ atPC => exact (actualNotClock atI atPC).elim
    | @endpoint _ _ _ _ _ _ atPC => exact (actualNotEndpoint atI atPC).elim
    | @receive _ _ _ _ _ _ atJ offset' => exact (pollNotReceive atI offset atJ offset').elim
    | @poll start next final trace effects j atJ offset' trap' grant' number' prepared' c' later patchHead _ path =>
      cases sameSite atI atJ
      rw [prepared] at prepared'
      cases prepared'
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.input] at receipts
      obtain ⟨head, receipts⟩ := receipts
      cases NativeInput.poll.inj head
      obtain ⟨suffix, remaining, replay, traceEq, tailEq, receiptEq, tailCert, head⟩ :=
        ih path receipts returned
      exact ⟨suffix, remaining, replay, by rw [traceEq]; rfl, by rw [tailEq]; rfl, receiptEq, tailCert,
        (patchHead a b peer).append head⟩
  | receive i atI offset trap grant number flags prepared c tail ih =>
    cases cert with
    | done => exact (atI.2.2.1 (by simp [pc, returned])).elim
    | @ordinary _ _ _ _ _ _ atJ ordinary => exact (ordinaryNotTrap atJ ordinary atI trap).elim
    | @clock _ _ _ _ _ _ _ atPC => exact (actualNotClock atI atPC).elim
    | @endpoint _ _ _ _ _ _ atPC => exact (actualNotEndpoint atI atPC).elim
    | @poll _ _ _ _ _ _ atJ offset' => exact (pollNotReceive atJ offset' atI offset).elim
    | @receive start next final trace effects j atJ offset' trap' grant' number' flags' prepared' c' later patchHead _ path =>
      cases sameSite atI atJ
      rw [prepared] at prepared'
      cases prepared'
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.input] at receipts
      obtain ⟨head, receipts⟩ := receipts
      cases NativeInput.receive.inj head
      obtain ⟨suffix, remaining, replay, traceEq, tailEq, receiptEq, tailCert, head⟩ :=
        ih path receipts returned
      exact ⟨suffix, remaining, replay, by rw [traceEq]; rfl, by rw [tailEq]; rfl, receiptEq, tailCert,
        (patchHead a b peer).append head⟩

/-- The same disjoint physical write can be scheduled at any finite
instruction boundary. An interior child cut retains the child's remaining
observations and synchronous completion semantics. -/
theorem Prefix.commute {place : Placement} {owner mid final : Machine}
    {before trace : List Observation} {effects actual : List Effect} {rest : List NativeInput}
    (pre : Prefix place owner mid before effects) (full : Finished place owner final trace actual)
    (cert : PeerPath place owner full.1)
    (receipt : actual.map Effect.input = effects.map Effect.input ++ rest)
    (outsideClock : link owner ≠ clockBase (pc owner))
    (outsideEndpoint : link owner ≠ endpointBase (pc owner))
    (a : Address) (b : BitVec 8) (peer : Peer place owner a) :
    ∃ remaining,
      trace = before ++ remaining ∧
      Prefix place (patch owner a b) (patch mid a b) before effects ∧
      Suffix place (patch owner a b) (patch mid a b) remaining (patch final a b) := by
  cases pre with
  | caller run =>
    obtain ⟨remaining, _, tail, eq, _, _, tailCert, shifted⟩ :=
      cert.cut run receipt full.2 a b peer
    exact ⟨remaining, eq, .caller shifted, .caller (tailCert.transport a b peer)⟩
  | @endpoint childState cut events external beforeChild run address returns checked src dst path =>
    obtain ⟨_, _, tail, eq, _, _, laterCert, shifted⟩ := cert.cut run receipt full.2 a b peer
    cases laterCert with
    | done => exact (outsideEndpoint ((by simp [pc, full.2] : pc final = link owner).symm.trans address)).elim
    | @ordinary _ _ _ _ _ _ fetched => exact (actualNotEndpoint fetched address).elim
    | @clock _ _ _ _ _ _ _ atPC => exact (clockNotEndpoint _ (atPC.symm.trans address)).elim
    | @poll _ _ _ _ _ _ fetched => exact (actualNotEndpoint fetched address).elim
    | @receive _ _ _ _ _ _ fetched => exact (actualNotEndpoint fetched address).elim
    | @endpoint _ _ _ _ _ _ atPC live ret checked' src' dst' child later mirror _ laterPath =>
      obtain ⟨rem, split, follow⟩ := child.1.prefix child.2 path
      obtain ⟨authorized, _, cuts⟩ := mirror a b peer
      obtain ⟨head, tail⟩ := cuts _ beforeChild rem path follow split
      have source := (readGPRPatch childState a b (r 10)).symm ▸ src
      have target := (readGPRPatch childState a b (r 11)).symm ▸ dst
      refine ⟨rem.map .endpoint ++ runTrace later, ?_,
        .endpoint shifted address returns authorized source target head,
        .endpoint (entry := patch childState a b) tail (laterPath.transport a b peer)⟩
      rw [eq, split, List.map_append]
      simp only [runTrace, List.append_assoc]
  | @clock childState cut events external beforeChild c run address ret stack checked path =>
    rw [List.map_append, List.append_assoc] at receipt
    obtain ⟨_, _, tail, eq, _, tailReceipt, laterCert, shifted⟩ := cert.cut run receipt full.2 a b peer
    cases laterCert with
    | done => exact (outsideClock ((by simp [pc, full.2] : pc final = link owner).symm.trans address)).elim
    | @ordinary _ _ _ _ _ _ fetched => exact (actualNotClock fetched address).elim
    | @endpoint _ _ _ _ _ _ atPC => exact (clockNotEndpoint _ (address.symm.trans atPC)).elim
    | @poll _ _ _ _ _ _ fetched => exact (actualNotClock fetched address).elim
    | @receive _ _ _ _ _ _ fetched => exact (actualNotClock fetched address).elim
    | @clock _ _ _ _ _ _ eventual atPC live returns childSP checked' child later mirror _ laterPath =>
      have agreeing : beforeChild.any (fun event => event.call.isSome) = true → c = eventual := by
        intro observed
        change (.clock eventual :: runEffects later).map Effect.input =
          (clockInputs c beforeChild).map Effect.input ++ rest at tailReceipt
        simp only [clockInputs, observed, if_true, List.cons_append, List.nil_append,
          List.map_cons, List.map_nil, Effect.input, List.cons.injEq] at tailReceipt
        exact (NativeInput.clock.inj tailReceipt.1).symm
      have matching := clockCompatible path agreeing
      obtain ⟨rem, split, follow⟩ := child.1.prefix child.2 matching
      obtain ⟨authorized, _, cuts⟩ := mirror a b peer
      obtain ⟨head, tail⟩ := cuts _ beforeChild rem matching follow split
      have preceding := clockCompatible head (fun seen => (agreeing seen).symm)
      refine ⟨rem.map .clock ++ runTrace later, ?_,
        .clock c shifted address ret stack authorized preceding,
        .clock (entry := patch childState a b) eventual tail (laterPath.transport a b peer)⟩
      rw [eq, split, List.map_append]
      simp only [runTrace, List.append_assoc]

end Discv5.ShellReceive.RISCV64.Linux
