import ImportedProofs.Discv5OnAddNode.X86_64JointEntry
namespace Discv5.OnAddNode.X86_64
open X86 Discv5.ENRDecode.X86_64
open Crypto.Baseline (Authority)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)

variable {base sha keccak : Val} {layout : LinkLayout} {sw kw : UInt32}
  {a b pointAuth verifyAuth : Authority} {s v : Cpu} {extent off : Nat}
  {wire : ByteArray}

private theorem common_execution {b' b'' : Authority} {off' : Nat} {wire' : ByteArray}
    (l : DecoderEntry base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire)
    (r : DecoderEntry base layout b b' b'' sha keccak sw kw v extent off' wire')
    (regs : s.regs = v.regs) (cap : scratchCapacity s = scratchCapacity v)
    (caller : a = b) (pt : pointAuth = b') (vr : verifyAuth = b'')
    (offset : off = off') (encoded : wire = wire')
    (fits : 10240 ≤ scratchCapacity s)
    {scope scope' : Crypto.Baseline.BorrowScope}
    (grants : DecoderGrants scope a pointAuth verifyAuth)
    (grants' : DecoderGrants scope' b b' b'')
    (df : s.flags.df = false) (df' : v.flags.df = false) :
    ∃ obs u x, Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire s obs u ∧
      Execution base layout b b' b'' sha keccak sw kw v extent off' wire' v obs x ∧
      SerialResult scope s u wire obs ∧ SerialResult scope' v x wire' obs := by
  subst b b' b'' off' wire'
  obtain ⟨u,x,⟨obs,first,second,bound⟩,lp,rp,ld,rd,ls,rs⟩ := l.joint r regs cap fits
  exact ⟨obs,u,x,first,second,
    ⟨ld,lp.platform df,bound,first.safe grants,fun p outside => ls p (fun w => outside (grants.caller.write p w))⟩,
    ⟨rd,rp.platform df',bound,second.safe grants',fun p outside => rs p (fun w => outside (grants'.caller.write p w))⟩⟩

end Discv5.OnAddNode.X86_64

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {l : Layout} {s : Cpu} {mode : LinkLayout} {t : Cpu}
    {e : Entry l s mode} {f : Entry l t mode}
    {ba bb : List Copy.X86_64.Observation} {ea eb : List Observation} {u w : Cpu}

open Discv5.ENRDecode.X86_64 (Deployment)

private theorem paired_decoder {d d' : Deployment mode} (a : Invocation d) (b : Invocation d')
    (place : d = d') (regs : a.cpu.regs = b.cpu.regs)
    (caller : a.caller = b.caller) (point : a.point = b.point) (verify : a.verify = b.verify)
    (offset : a.off = b.off) (wire : a.wire = b.wire) (room : 10240 ≤ d.scratch.bytes) :
    ∃ obs x y, a.Completed obs x ∧ SerialResult d.scope a.cpu x a.wire obs ∧
      b.Completed obs y ∧ SerialResult d'.scope b.cpu y b.wire obs := by
  subst d'
  obtain ⟨obs,x,y,path,path',left,right⟩ := common_execution a.entry b.entry regs
    (a.header.trans b.header.symm) caller point verify offset wire
    (by rw [a.header]; exact room) a.grants b.grants a.forward b.forward
  obtain ⟨_,ret⟩ := left.finished.returned
  obtain ⟨_,ret'⟩ := right.finished.returned
  exact ⟨obs,x,y,⟨path,ret.pc,path.first a.external⟩,left,⟨path',ret'.pc,path'.first b.external⟩,right⟩

theorem decoder_trace (a : Front e ba ea u) (b : Front f bb eb w)
    (regs : s.regs = t.regs) (pc : s.rip = t.rip)
    (caller : e.decoder.caller = f.decoder.caller) (point : e.decoder.point = f.decoder.point)
    (verify : e.decoder.verify = f.decoder.verify) :
    ∃ obs x y, a.decoder.Completed obs x ∧
      SerialResult (deployment l s mode).scope a.decoder.cpu x a.decoder.wire obs ∧
      b.decoder.Completed obs y ∧
      SerialResult (deployment l t mode).scope b.decoder.cpu y b.decoder.wire obs := by
  refine paired_decoder a.decoder b.decoder ?_ (decoder_regs a b regs) ?_ ?_ ?_
    (a.offset.trans b.offset.symm) (a.wire.trans b.wire.symm) (Nat.le_refl 10240)
  · simp only [deployment,pc]
  · rw [a.authorities.1,b.authorities.1,caller]
  · rw [a.authorities.2.1,b.authorities.2.1,point]
  · rw [a.authorities.2.2,b.authorities.2.2,verify]

end Discv5.OnAddNode.X86_64
