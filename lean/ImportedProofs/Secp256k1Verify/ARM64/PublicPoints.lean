import ImportedProofs.Secp256k1Verify.ARM64.PublicPrepare
import ImportedProofs.Secp256k1Verify.ARM64.PublicCalls
import ImportedProofs.Secp256k1Verify.ARM64.PublicFailures
import ImportedProofs.Secp256k1Verify.ARM64.Serial
import ImportedProofs.Secp256k1PointAdd.ARM64.PublicReturn
import ImportedProofs.Secp256k1PointAffine.ARM64.PublicSuffix

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.ModPow.ARM64 (PublicFlow paired_flow fixedRegisters operations address)

set_option maxRecDepth 22000
set_option maxHeartbeats 10000000

theorem SumTrace.public_trace {base : Word} {s t : State}
    (pcS : s.pc = base + 0x278#64) (pcT : t.pc = base + 0x278#64)
    (stack : s.sp = t.sp) (liveS : s.status = .Running) (liveT : t.status = .Running)
    {a b : List InstructionObservation} (left : SumTrace base s a) (right : SumTrace base t b) : a = b := by
  obtain ⟨ia, _, _, ga, sa, rfl⟩ := left
  obtain ⟨ib, _, _, gb, sb, rfl⟩ := right
  have ra := Site.sum.operands base s pcS
  have rb := Site.sum.operands base t pcT
  have input : Secp256k1PointAdd.ARM64.SamePublic ia ib := by
    constructor
    · rw [ga, gb]
      exact ra.stack.trans (stack.trans rb.stack.symm)
    · rw [ga, gb]
      exact ra.destination.trans ((congrArg (· + 384#64) stack).trans rb.destination.symm)
    · intro i
      rw [ga, gb]
      cases i
      · exact ra.first.trans ((congrArg (· + 192#64) stack).trans rb.first.symm)
      · exact ra.second.trans ((congrArg (· + 288#64) stack).trans rb.second.symm)
    · rw [ga, gb]
      exact ra.lr.trans rb.lr.symm
  exact congrArg₂ List.append (Site.sum.public_entry pcS pcT stack liveS liveT) (sa.public_trace input sb)

theorem NormalizeTrace.public_trace {base : Word} {s t : State}
    (pcS : s.pc = base + 0x288#64) (pcT : t.pc = base + 0x288#64)
    (stack : s.sp = t.sp) (liveS : s.status = .Running) (liveT : t.status = .Running)
    {a b : List InstructionObservation} (left : NormalizeTrace s a) (right : NormalizeTrace t b) : a = b := by
  obtain ⟨ca, sa, rfl⟩ := left
  obtain ⟨cb, sb, rfl⟩ := right
  have ra := Site.normalize.operands base s pcS
  have rb := Site.normalize.operands base t pcT
  have input : Secp256k1PointAffine.ARM64.WrapperPublic
      (Secp256k1PointAffine.ARM64.wrapperView (Site.normalize.enter s))
      (Secp256k1PointAffine.ARM64.wrapperView (Site.normalize.enter t)) :=
    ⟨ra.pc.trans rb.pc.symm, ra.stack.trans (stack.trans rb.stack.symm),
      ra.destination.trans ((congrArg (· + 480#64) stack).trans rb.destination.symm),
      ra.first.trans ((congrArg (· + 384#64) stack).trans rb.first.symm), ra.lr.trans rb.lr.symm⟩
  exact congrArg₂ List.append (Site.normalize.public_entry pcS pcT stack liveS liveT)
    (input.full_trace ca.view cb.view sa sb)

private def affineXFlow : PublicFlow :=
  [(affineX[0]!, [15#5, 26#5])] ++ fixedRegisters [15#5, 26#5] (affineX.drop 1)

private def comparePointFlow : PublicFlow :=
  [(comparePoint[0]!, [15#5]), (comparePoint[1]!, [15#5]), (comparePoint[2]!, [])] ++
    fixedRegisters [] ((comparePoint.drop 3).take 8)

private theorem comparePointSplit : comparePoint = operations comparePointFlow ++ comparePoint.drop 11 := by
  decide +kernel

open Arm64 in
private theorem comparePointLast (s : State) :
    decodedEvents (comparePoint.drop 11) s = [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩] := by
  rfl

private theorem comparePointLastStatus (s : State) :
    (runDecoded (comparePoint.drop 11) s).status = s.status := rfl

attribute [local irreducible] runDecoded

theorem DecisionTrace.public_trace {s t u v : State} {a b : List InstructionObservation}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (table : s.readReg64 .x26 = t.readReg64 .x26)
    (left : DecisionTrace s u a) (right : DecisionTrace t v b)
    (liveU : u.status = .Running) (liveV : v.status = .Running) : a = b := by
  obtain ⟨_, _, rfl, rfl, rfl, rfl, ma, pa, sa, la, lra⟩ := left
  obtain ⟨_, _, rfl, rfl, rfl, rfl, mb, pb, sb, lb, lrb⟩ := right
  have registers : PublicRegisters [26#5] s t := by
    refine ⟨pc, sp, ?_⟩
    intro r h
    obtain rfl := List.mem_singleton.mp h
    exact table
  obtain ⟨obs, reg⟩ := paired_flow affineXFlow registers (fun h => by cases h) (by decide +kernel) la lb
  have args : PublicRegisters [26#5] (runDecoded affineX s) (runDecoded affineX t) := by
    refine ⟨reg.pc, reg.stack, ?_⟩
    intro r h
    obtain rfl := List.mem_singleton.mp h
    exact ma.trans (table.trans mb.symm)
  have red := reduce_trace args lra lrb
  have after : PublicRegisters [] (runDecoded reduceOrder (runDecoded affineX s))
      (runDecoded reduceOrder (runDecoded affineX t)) :=
    ⟨pa.trans ((congrArg (· + 52#64) pc).trans pb.symm), sa.trans (sp.trans sb.symm),
      fun _ h => (List.not_mem_nil h).elim⟩
  let beforeS := runDecoded reduceOrder (runDecoded affineX s)
  let beforeT := runDecoded reduceOrder (runDecoded affineX t)
  have liveBefore (x : State) (h : (runDecoded comparePoint x).status = .Running) :
      (runDecoded (operations comparePointFlow) x).status = .Running := by
    rw [comparePointSplit, Crypto.Poly1305.ARM64.run_append] at h
    rwa [comparePointLastStatus] at h
  obtain ⟨check, final⟩ := paired_flow comparePointFlow after (fun h => by cases h)
    (by decide +kernel) (liveBefore beforeS liveU) (liveBefore beforeT liveV)
  have pointTrace : decodedEvents comparePoint beforeS = decodedEvents comparePoint beforeT := by
    rw [comparePointSplit, decodedEvents_append, decodedEvents_append, check, comparePointLast,
      comparePointLast, final.pc, final.stack]
  change decodedEvents affineX s = decodedEvents affineX t at obs
  rw [obs, red, pointTrace]

theorem VerdictTrace.public_trace {s t p q u v : State} {a b : List InstructionObservation}
    (same : WrapperPublic s t) (pc : p.pc = q.pc) (sp : p.sp = q.sp)
    (table : p.readReg64 .x26 = q.readReg64 .x26)
    (left : VerdictTrace s p u a) (right : VerdictTrace t q v b) (endPC : u.pc = v.pc) :
    a = b := by
  obtain ⟨x, _, _, da, pa, sa, la, oa, wa, rfl⟩ := left
  obtain ⟨y, _, _, db, pb, sb, lb, ob, wb, rfl⟩ := right
  have finishPC : x.pc = y.pc := by rw [pa, pb, same.pc]
  have finishSP : x.sp = y.sp := by rw [sa, sb, same.sp]
  exact congrArg₂ List.append (da.public_trace pc sp table db la lb)
    (publication_trace finishPC finishSP (oa.trans (same.destination.trans ob.symm)) wa wb la lb endPC)

end Discv5.Imported.Secp256k1Verify.ARM64
