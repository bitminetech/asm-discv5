import ImportedProofs.Discv5ENRDecode.X86HashSchedule
import ImportedProofs.Discv5ENRDecode.X86ParserSchedule
import ImportedProofs.Discv5ENRDecode.X86HeaderSchedule
import ImportedProofs.Discv5ENRDecode.X86LoadSchedule
import ImportedProofs.Discv5ENRDecode.X86ZeroSchedule
import ImportedProofs.Discv5ENRDecode.X86PrivateStack

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (BorrowScope KeepsBorrowed CallAccess DataRace)
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDVerify.X86_64 (CopySchedule)

set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

variable {outer : BorrowScope} {env : Environment outer} {base sha keccak : Val} {layout : LinkLayout}
  {a pointAuth verifyAuth : Authority} {s t u v : Cpu} {left right : List Observation}
  {ops : List Event} {sw kw : UInt32} {extent off n : Nat} {wire : ByteArray}

/-- The full register file and memory at one segment's exit are the initial
    machine of the next. The global tick advances once per instruction. -/
inductive Interleaved (env : Environment outer) (base : Val) (layout : LinkLayout)
    (a pointAuth verifyAuth : Authority) (sha keccak : Val) : Nat → Cpu → List Observation → Cpu → Prop
  | parent {tick t ops u} (run : LinkedSchedule (family base layout) a env tick t ops u) :
      Interleaved env base layout a pointAuth verifyAuth sha keccak tick t (ops.map Observation.scalar) u
  | point {tick t ops u} (run : LinkedSchedule (pointFamily (pointBase base layout)) pointAuth env tick t ops u) :
      Interleaved env base layout a pointAuth verifyAuth sha keccak tick t (ops.map Observation.scalar) u
  | verify {tick t ops u} (run : LinkedSchedule (fullFamily (verifyBase base layout)) verifyAuth env tick t ops u) :
      Interleaved env base layout a pointAuth verifyAuth sha keccak tick t (ops.map Observation.scalar) u
  | clear {tick t steps u} (run : LeafSchedule Discv5.Zero.X86_64.fetch Fill.watch env t.rip tick t steps u) :
      Interleaved env base layout a pointAuth verifyAuth sha keccak tick t (steps.map Observation.clear) u
  | parse {tick t fuel trace u} (run : Parser.Scheduled (parseBase base layout) a env tick fuel t trace u) :
      Interleaved env base layout a pointAuth verifyAuth sha keccak tick t (trace.map Observation.parse) u
  | load {tick t steps u}
      (run : LeafSchedule Discv5.LoadBE.X86_64.fetch Discv5.LoadBE.X86_64.observe env t.rip tick t steps u) :
      Interleaved env base layout a pointAuth verifyAuth sha keccak tick t (steps.map (Observation.load t.rip)) u
  | copy {tick t steps u} (run : CopySchedule env t.rip (Discv5.Copy.X86_64.continuation t) tick t steps u) :
      Interleaved env base layout a pointAuth verifyAuth sha keccak tick t (steps.map Observation.copy) u
  | header {tick t steps u}
      (run : LeafSchedule Discv5.RLPHeader.X86_64.fetch Discv5.RLPHeader.X86_64.observe env t.rip tick t steps u) :
      Interleaved env base layout a pointAuth verifyAuth sha keccak tick t (steps.map Observation.header) u
  | hash {tick t n ops u} (run : HashSchedule (hashBase base) sha keccak env tick t n ops u) :
      Interleaved env base layout a pointAuth verifyAuth sha keccak tick t
        ((allEvents (hashBase base) sha keccak t n ops).map Observation.scalar) u
  | trans {tick t u v left right} (first : Interleaved env base layout a pointAuth verifyAuth sha keccak tick t left u)
      (last : Interleaved env base layout a pointAuth verifyAuth sha keccak (tick + left.length) u right v) :
      Interleaved env base layout a pointAuth verifyAuth sha keccak tick t (left ++ right) v

def Lift (env : Environment outer) (base : Val) (layout : LinkLayout)
    (a pointAuth verifyAuth : Authority) (sha keccak : Val) (t : Cpu) (steps : List Observation) (u : Cpu) :=
  ∀ tick actual, KeepsBorrowed outer t.mem.read (Mem.read actual) →
    ∃ last : Mem, Interleaved env base layout a pointAuth verifyAuth sha keccak tick {t with mem := actual} steps {u with mem := last} ∧
      KeepsBorrowed outer u.mem.read last.read

theorem Lift.append (first : Lift env base layout a pointAuth verifyAuth sha keccak t left u)
    (last : Lift env base layout a pointAuth verifyAuth sha keccak u right v) :
    Lift env base layout a pointAuth verifyAuth sha keccak t (left ++ right) v := by
  intro tick actual kept
  obtain ⟨m, prefixRun, between⟩ := first tick actual kept
  obtain ⟨final, suffixRun, after⟩ := last (tick + left.length) m between
  exact ⟨final, .trans prefixRun suffixRun, after⟩

end Discv5.ENRDecode.X86_64
