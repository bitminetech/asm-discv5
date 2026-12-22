import ImportedProofs.Discv5ENRDecode.ARM64CheckScalar
import ImportedProofs.Discv5ENRDecode.ARM64CheckPoints

namespace Discv5.ENRDecode.ARM64.Check

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1 Crypto.Secp256k1.Verify.ARM64
open Discv5.IDVerify.Supplier.ARM64
open Curve (after take_span)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

variable {b : BitVec 64} {s t u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.Secp256k1.Verify (Cell scalarAt)

def order : List Cell → List (Fin 8) → Bool
  | held, [] => held.contains .u1 && held.contains .u2
  | held, j :: tail => held.contains (scalarAt j).left &&
    (scalarAt j).right.elim true held.contains && order ((scalarAt j).dst :: held) tail

abbrev Words (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop) (sp : BitVec 64) (held : List Cell) :=
  ∀ j ∈ held, availableSpan mark known (j.address sp) 32

theorem scalars {held : List Cell} {indices} {v}
    (steps : ScalarRun b indices s v es t) (valid : order held indices = true)
    (words : Words mark known s.sp held)
    (table : availableSpan mark known (s.readReg64 .x26) 72)
    (exp : availableSpan mark known (b + 0x13e0#64) 32) :
    ReplayReady mark known (es.map observationAccesses) ∧ t.sp = s.sp ∧
    availableSpan mark (after known es) (t.sp + 672#64) 32 ∧
    availableSpan mark (after known es) (t.sp + 704#64) 32 := by
  induction steps generalizing known held with
  | done =>
    simp only [order,Bool.and_eq_true,List.contains_iff_mem] at valid
    exact ⟨True.intro,rfl,words .u1 valid.1,words .u2 valid.2⟩
  | @next j rest s u t v first later p q ih =>
    simp only [order,Bool.and_eq_true,List.contains_iff_mem] at valid
    obtain ⟨⟨left,right⟩,tail⟩ := valid
    have second : availableSpan mark known (secondPtr b s.sp (scalarAt j)) 32 := by
      unfold secondPtr
      cases h : (scalarAt j).right with
      | none => exact exp
      | some x =>
        rw [h] at right
        exact words x (List.contains_iff_mem.mp right)
    obtain ⟨ready,out⟩ := scalar p (words _ left) second table
    have keep := p.result
    have start : Words mark (after known first) u.sp ((scalarAt j).dst :: held) := by
      rw [keep.stack]
      intro cell mem
      rcases List.mem_cons.mp mem with rfl | earlier
      · exact out
      · exact availableSpan_after (words cell earlier) _
    obtain ⟨run,sp,x,y⟩ := ih tail start
      (by rw [keep.pool]; exact availableSpan_after table _) (availableSpan_after exp _)
    unfold after
    rw [List.map_append,replayReady_append,replayWritten_append]
    exact ⟨⟨ready,run⟩,sp.trans keep.stack,x,y⟩

def inputs : List Cell := [.r,.s,.e,.one,.r2]

structure PreparedData (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop) (b : BitVec 64) (s : State) : Prop where
  words : Words mark known s.sp inputs
  table : availableSpan mark known (primePool b) 464
  key : availableSpan mark known (s.sp + 0#64) 96
  gen : availableSpan mark known (s.sp + 96#64) 96
  pool : s.readReg64 .x26 = b + 4792#64

theorem calculation {r a e q} (z : Site b v) (p : Calculation b s r a e q es t)
    (d : PreparedData mark known b s) :
    ReplayReady mark known (es.map observationAccesses) ∧ t.sp = s.sp ∧
    availableSpan mark (after known es) (s.sp + 480#64) 32 := by
  cases p with
  | @run u v first second fields product _ =>
    obtain ⟨ok,sp,left,right⟩ := scalars fields (held := inputs) (by decide +kernel) d.words
      (by
        have part := take_span d.table 104 72 (by decide)
        rw [primePool,BitVec.add_assoc] at part
        rw [d.pool]
        exact part)
      (by
        have part := take_span d.table 400 32 (by decide)
        rw [primePool,BitVec.add_assoc] at part
        exact part)
    have args : Points mark (after known first) b u :=
      ⟨availableSpan_after d.table _,by rw [sp]; exact availableSpan_after d.key _,
       by rw [sp]; exact availableSpan_after d.gen _,left,right⟩
    obtain ⟨finish,x,same⟩ := points z product args
    unfold after
    rw [List.map_append,replayReady_append,replayWritten_append]
    rw [sp] at x
    exact ⟨⟨ok,finish⟩,same.trans sp,x⟩

end Discv5.ENRDecode.ARM64.Check
