import ImportedProofs.Discv5ENRDecode.X86ScheduledResult
import ImportedProofs.Discv5ENRDecode.X86PairedEntry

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

open Rlp.Reference (Record recordAt)
open Crypto.X86_64 (Event)
open Discv5.Hash.X86_64 (allEvents)

variable {base sha keccak : Val} {layout : LinkLayout} {sw kw : UInt32}
  {a b pointAuth verifyAuth : Authority} {s t u v w x y z : Cpu} {extent off : Nat}
  {wire : ByteArray} {rows : Array Record} {one two : List Event} {fuel : Nat}
  {e : Edge} {n : Nat}

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000


open Crypto.X86_64 (Environment)

variable {d : Deployment layout}

/-- The layout and permissions are fixed by the loader and caller. The
    ByteList (including its offset and unused room) is a public transport
    buffer. The scratch payload, stack below the link, output, and ambient
    memory need not agree. Only the initial registers used here are fixed. -/
structure PublicInput (left right : Invocation d) : Prop where
  regs : left.cpu.regs = right.cpu.regs
  caller : left.caller = right.caller
  point : left.point = right.point
  verify : left.verify = right.verify
  offset : left.off = right.off
  encoded : left.wire = right.wire
  visible : ∀ p, d.visible p → left.cpu.mem.read p = right.cpu.mem.read p

private theorem paired_runs {b' b'' : Authority} {off' : Nat} {wire' : ByteArray}
    (l : DecoderEntry base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (r : DecoderEntry base layout b b' b'' sha keccak sw kw v extent off' wire')
    (regs : s.regs = v.regs) (cap : scratchCapacity s = scratchCapacity v)
    (caller : a = b) (pt : pointAuth = b') (vr : verifyAuth = b'')
    (offset : off = off') (encoded : wire = wire') :
    ∃ obs u x, Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire s obs u ∧
      Execution base layout b b' b'' sha keccak sw kw v extent off' wire' v obs x ∧
      u.rip = returnPC s ∧ x.rip = returnPC v := by
  subst b b' b'' off' wire'
  obtain ⟨u, x, ⟨obs, first, second⟩, pc, pc'⟩ := l.pair r regs cap
  exact ⟨obs, u, x, first, second, pc, pc'⟩

theorem Invocation.public (left right : Invocation d) (envA envB : Environment d.scope)
    (tickA tickB : Nat) (same : PublicInput left right) :
    ∃ obs u x, left.Scheduled envA tickA obs u ∧ right.Scheduled envB tickB obs x := by
  obtain ⟨obs, u, x, run, run', pc, pc'⟩ :=
    paired_runs left.entry right.entry same.regs (left.header.trans right.header.symm)
      same.caller same.point same.verify same.offset same.encoded
  have l : left.Completed obs u := ⟨run, pc, run.first left.external⟩
  have r : right.Completed obs x := ⟨run', pc', run'.first right.external⟩
  obtain ⟨_, first, _⟩ := l.schedule envA tickA
  obtain ⟨_, second, _⟩ := r.schedule envB tickB
  exact ⟨obs, _, _, first, second⟩

end Discv5.ENRDecode.X86_64
