import ImportedProofs.Secp256k1LiftX.X86_64.RootPublic
import ImportedProofs.Secp256k1LiftX.X86_64.Publish

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length fieldCode)
open Crypto.P256.ModPow.X86_64 (copy_public copy_control)
open Crypto.Poly1305.X86_64 (dataEvents execute_append immediate)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)

theorem PublicInputs.square_trace {s t p q : Cpu} {a b : Authority} (same : PublicInputs s t)
    (left : RootSquared s p a) (right : RootSquared t q b)
    (activeP : (execute squareCode p).ms = none) (activeQ : (execute squareCode q).ms = none) :
    parentTrace squareCode p = parentTrace squareCode q := by
  have pc : p.rip = q.rip := by rw [left.location, right.location, same.pc]
  have data : dataEvents squareCode p = dataEvents squareCode q := by
    rw [observe_square p left.context.live, observe_square q right.context.live,
      left.context.stack, right.context.stack, same.stack]
  exact parent_public wrapper_checks.2.2.2.2.1 pc activeP activeQ data

theorem PublicInputs.one_trace {s t p q : Cpu} {a b : Authority} (same : PublicInputs s t)
    (left : SquareDecision s p (execute squareCode p) a) (right : SquareDecision t q (execute squareCode q) b)
    (okP : squareMatches (coordinate s).value) (okQ : squareMatches (coordinate t).value) :
    parentTrace storeOne (execute squareCode p) = parentTrace storeOne (execute squareCode q) := by
  let u := execute squareCode p
  let v := execute squareCode q
  have pc : u.rip = v.rip := by rw [left.accepted okP, right.accepted okQ, same.pc]
  have data : dataEvents storeOne u = dataEvents storeOne v := by
    rw [show dataEvents storeOne u = _ from literal_events u left.context.live 128 1,
      show dataEvents storeOne v = _ from literal_events v right.context.live 128 1,
      left.context.stack, right.context.stack, same.stack]
  exact parent_public wrapper_checks.2.2.2.2.2.1 pc (one_store u left.context.live).live
    (one_store v right.context.live).live data

theorem PublicInputs.decoded_trace {s t p q u v : Cpu} {a b : Authority} (same : PublicInputs s t)
    (h : Invocation s a) (k : Invocation t b)
    (tag : recognizedTag (tagByte s)) (reduced : (coordinate s).value < prime)
    (okP : squareMatches (coordinate s).value) (okQ : squareMatches (coordinate t).value)
    (ready : RadicandReady s a) (peer : RadicandReady t b)
    (rootP : RootSquared s p a) (rootQ : RootSquared t q b)
    (decodedP : DecodedY s p u a) (decodedQ : DecodedY t q v b)
    (c : SquarePower s a) (d : SquarePower t b) :
    decodedTrace c p = decodedTrace d q := by
  obtain ⟨cp, _, ctxP, pcP, expP, squareP⟩ := rootP.trace
  obtain ⟨cq, _, ctxQ, pcQ, expQ, squareQ⟩ := rootQ.trace
  have root := same.root_trace h k tag reduced ready peer cp cq ctxP ctxQ pcP pcQ expP expQ squareP squareQ
  have rootEq : rootTrace c = rootTrace d := root
  obtain ⟨_, _, gateP, onePC, oneCtx, decode⟩ := decodedP.trace
  obtain ⟨_, _, gateQ, twoPC, twoCtx, decodeQ⟩ := decodedQ.trace
  have square := same.square_trace rootP rootQ gateP.context.live gateQ.context.live
  have one := same.one_trace gateP gateQ okP okQ
  have pc : (execute storeOne (execute squareCode p)).rip = (execute storeOne (execute squareCode q)).rip := by
    rw [onePC, twoPC, same.pc]
  have leaf := h.field_public (site := .decode) k same.pc oneCtx twoCtx (same.locations oneCtx twoCtx pc)
    onePC twoPC decode decodeQ
  dsimp only [decodedTrace]
  rw [rootEq, square, one, leaf]

theorem PublicInputs.parity_trace {s t p q u v : Cpu} {a b : Authority} (same : PublicInputs s t)
    (h : Invocation s a) (k : Invocation t b) (left : DecodedY s p u a) (right : DecodedY t q v b) :
    parentTrace parityCode u = parentTrace parityCode v := by
  have pc : u.rip = v.rip := by rw [left.pc, right.pc, same.pc]
  have data : dataEvents parityCode u = dataEvents parityCode v := by
    rw [parity_events, parity_events, left.context.stack, right.context.stack, same.stack]
  have nearU : canonical (u.rip + 86#64) = true := by
    rw [left.pc, BitVec.add_assoc]
    exact h.near 0x1eb (by change _ < 0x14e8; decide)
  have nearV : canonical (v.rip + 86#64) = true := by
    rw [right.pc, BitVec.add_assoc]
    exact k.near 0x1eb (by change _ < 0x14e8; decide)
  exact parent_public wrapper_checks.2.2.2.2.2.2.1 pc (parity_gate _ left.context.live nearU).2.2.2.2.2.1
    (parity_gate _ right.context.live nearV).2.2.2.2.2.1 data

theorem PublicInputs.selected_trace {s t p q u v w z : Cpu} {a b : Authority} (same : PublicInputs s t)
    (h : Invocation s a) (k : Invocation t b)
    (tag : recognizedTag (tagByte s)) (reduced : (coordinate s).value < prime)
    (okP : squareMatches (coordinate s).value) (okQ : squareMatches (coordinate t).value)
    (ready : RadicandReady s a) (peer : RadicandReady t b)
    (rootP : RootSquared s p a) (rootQ : RootSquared t q b)
    (left : SelectedY s p u w a) (right : SelectedY t q v z b)
    (c : SquarePower s a) (d : SquarePower t b) :
    selectedTrace c p u = selectedTrace d q v := by
  obtain ⟨_, _, decodedP, minusP⟩ := left.trace
  obtain ⟨_, _, decodedQ, minusQ⟩ := right.trace
  have decoded := same.decoded_trace h k tag reduced okP okQ ready peer rootP rootQ decodedP decodedQ c d
  have parity := same.parity_trace h k decodedP decodedQ
  have eq : correctParity s ↔ correctParity t := by simp only [correctParity, same.x, same.tag]
  dsimp only [selectedTrace]
  rw [decoded, parity]
  by_cases yes : correctParity s
  · rw [if_pos yes, if_pos (eq.mp yes)]
  · have no : ¬correctParity t := fun yesT => yes (eq.mpr yesT)
    rw [if_neg yes, if_neg no]
    obtain ⟨pcP, ctxP, negP⟩ := minusP yes
    obtain ⟨pcQ, ctxQ, negQ⟩ := minusQ no
    let gateP := execute parityCode u
    let gateQ := execute parityCode v
    have nearP : canonical (u.rip + 86#64) = true := by
      rw [decodedP.pc, BitVec.add_assoc]
      exact h.near 0x1eb (by change _ < 0x14e8; decide)
    have nearQ : canonical (v.rip + 86#64) = true := by
      rw [decodedQ.pc, BitVec.add_assoc]
      exact k.near 0x1eb (by change _ < 0x14e8; decide)
    obtain ⟨pPC, _, pSP, _, _, pLive, _⟩ := parity_gate u decodedP.context.live nearP
    obtain ⟨qPC, _, qSP, _, _, qLive, _⟩ := parity_gate v decodedQ.context.live nearQ
    have pc : gateP.rip = gateQ.rip := by
      rw [pPC, qPC, if_neg (fun seen => yes (decodedP.matches.mp seen)),
        if_neg (fun seen => no (decodedQ.matches.mp seen)), decodedP.pc, decodedQ.pc, same.pc]
    have zero : dataEvents storeZero gateP = dataEvents storeZero gateQ := by
      rw [show dataEvents storeZero gateP = _ from literal_events gateP pLive 160 0,
        show dataEvents storeZero gateQ = _ from literal_events gateQ qLive 160 0,
        pSP, qSP, decodedP.context.stack, decodedQ.context.stack, same.stack]
    have store := parent_public wrapper_checks.2.2.2.2.2.2.2.1 pc ctxP.live ctxQ.live zero
    have leafPC : (execute storeZero gateP).rip = (execute storeZero gateQ).rip := by
      rw [pcP, pcQ, same.pc]
    have leaf := h.field_public (site := .negate) k same.pc ctxP ctxQ (same.locations ctxP ctxQ leafPC) pcP pcQ negP negQ
    rw [store, leaf]

theorem publish_public {s t : Cpu} (same : PublicLocations s t) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace publish s = parentTrace publish t := by
  rw [parent_publicEvents wrapper_checks.2.2.2.2.2.2.2.2.1,
    parent_publicEvents wrapper_checks.2.2.2.2.2.2.2.2.1]
  have one := copy_public .rsp .rbx 64 32 (fun _ => 5) (fun _ => 4) 4
    liveS liveT (by decide) (by decide) same.pc same.stack same.output
  have a := copy_control s .rsp .rbx 64 32 (fun _ => 5) (fun _ => 4) 4 liveS (by decide)
  have b := copy_control t .rsp .rbx 64 32 (fun _ => 5) (fun _ => 4) 4 liveT (by decide)
  have pc : (execute publishY s).rip = (execute publishY t).rip := by
    rw [show (execute publishY s).rip = _ from a.pc, show (execute publishY t).rip = _ from b.pc, same.pc]
  have table : (execute publishY s).regs.get .r15 = (execute publishY t).regs.get .r15 :=
    (a.regs .r15 (by decide)).trans (same.table.trans (b.regs .r15 (by decide)).symm)
  have output : (execute publishY s).regs.get .rbx = (execute publishY t).regs.get .rbx :=
    (a.regs .rbx (by decide)).trans (same.output.trans (b.regs .rbx (by decide)).symm)
  have two := copy_public .r15 .rbx 40 64 (fun _ => 4) (fun _ => 4) 4
    a.live b.live (by decide) (by decide) pc table output
  have c := copy_control (execute publishY s) .r15 .rbx 40 64 (fun _ => 4) (fun _ => 4) 4 a.live (by decide)
  have d := copy_control (execute publishY t) .r15 .rbx 40 64 (fun _ => 4) (fun _ => 4) 4 b.live (by decide)
  unfold publish
  rw [publicEvents_append, publicEvents_append, publicEvents_append, publicEvents_append,
    show publicEvents publishY s = publicEvents publishY t from one,
    show publicEvents publishZ (execute publishY s) = publicEvents publishZ (execute publishY t) from two,
    execute_append, execute_append]
  change _ ++ [((execute publishZ (execute publishY s)).rip, immediate .rax 0, [])] =
    _ ++ [((execute publishZ (execute publishY t)).rip, immediate .rax 0, [])]
  rw [show (execute publishZ (execute publishY s)).rip = _ from c.pc,
    show (execute publishZ (execute publishY t)).rip = _ from d.pc, pc]

def maxSteps : Nat := rootLimit + squareCode.length + storeOne.length + 5 + (fieldCode .mul).length +
  parityCode.length + storeZero.length + 5 + (fieldCode .sub).length + publish.length + leaveCode.length

theorem selected_bound {s : Cpu} {a : Authority} (c : SquarePower s a) (before decoded : Cpu) :
    (selectedTrace c before decoded).length + publish.length + leaveCode.length ≤ maxSteps := by
  have root := root_trace_bound c
  dsimp only [selectedTrace, maxSteps]
  split <;> simp only [decodedTrace, List.length_append, parent_trace_length,
    CallSite.field_trace_length, CallSite.fieldOp] <;> omega

end Discv5.Imported.Secp256k1LiftX.X86_64
