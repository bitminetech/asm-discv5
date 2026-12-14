import ImportedProofs.Discv5ENRDecode.X86PairedFinish
import ImportedProofs.Discv5ENRDecode.X86ParserEvents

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


variable {events other : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace second : List Rlp.Baseline.Event}

theorem DecoderContext.pair_parse (l : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (r : DecoderContext base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire) (regs : s.regs = v.regs)
    (enough : 10240 ≤ scratchCapacity s)
    (lc : Cleared base layout a s t events) (rc : Cleared base layout a v w other)
    (p : Parsed base layout a s t u extent off wire len trace)
    (q : Parsed base layout a v w x extent off wire len second) :
    CommonReturn base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire u x := by
  have h := l.scan.mapping
  have k := r.scan.mapping
  cases parsed : Discv5.RLPDecode.reference .enr wire with
  | error failure =>
    obtain ⟨_, _, y, steps, eq, done, _⟩ := p.reject lc h l.separate enough parsed
    obtain ⟨_, _, z, steps', eq', done', _⟩ := q.reject rc k r.separate enough parsed
    refine ⟨y, z, .parent steps.1 steps'.1 ?_, done.pc, done'.pc⟩
    simp only [eq, eq', rejectEvents, leaveEvents, regs]
  | ok rows =>
    have preEq : prefixEvents base s off rows = prefixEvents base v off rows := by
      cases s; cases v; dsimp only at regs; subst_vars; rfl
    have first := p.prefix_result lc h l.separate l.scan.table l.scan.input l.scan.load l.scan.valid parsed enough
    have last := q.prefix_result rc k r.separate r.scan.table r.scan.input r.scan.load r.scan.valid parsed enough
    rcases first with ⟨_, bad, _, _, y, steps, eq, done, _⟩ |
      ⟨shape, _, c, y, _, steps, eq, cp, call, pc, ready, _, _, pr, prepared⟩
    · obtain ⟨_, _, _, _, z, steps', eq', done', _⟩ := last.resolve_right fun ok => bad ok.1
      refine ⟨y, z, .parent steps.1 steps'.1 ?_, done.pc, done'.pc⟩
      simp only [eq, eq', preEq, rejectEvents, leaveEvents, regs]
    obtain ⟨_, _, c', z, _, steps', eq', cp', call', pc', ready', _, _, pr', prepared'⟩ :=
      last.resolve_left fun no => no.2.1 shape
    have path := (ScanPath.parent steps).trans (.load .sequence call)
    have path' := (ScanPath.parent steps').trans (.load .sequence call')
    have fixed := ((lc.stable h.toClearRights).trans (p.stable l.write)).trans
      (show Stable a u y from path.keeps_unwritable)
    have fixed' := ((rc.stable k.toClearRights).trans (q.stable r.write)).trans
      (show Stable a x z from path'.keeps_unwritable)
    refine Paired.finish (.scan path path' ?_)
      (l.pair_sequence r regs enough parsed shape ready ready' pc pc' fixed fixed')
    rw [eq, eq', preEq, call.events pr cp prepared.start, call'.events pr' cp' prepared'.start]
    simp only [localBase, dataBase, regs]

end Discv5.ENRDecode.X86_64
