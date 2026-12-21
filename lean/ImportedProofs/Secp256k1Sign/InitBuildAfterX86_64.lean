import ImportedProofs.Secp256k1Sign.InitLeafX86_64
import ImportedProofs.Secp256k1Sign.InitNestedX86_64

namespace Discv5.Init.X86_64.Build

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change (Same)
open Discv5.RecordBuild.X86_64 (statePtr)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 44000
set_option maxHeartbeats 4000000

theorem Call.Scheduled.resume {s v : Cpu} {f : Frame} {l : LinkLayout}
    {base} {x : Input} {a : Call l base x}
    {e : a.Environment} {tick tr xs} {c : Config} {d : Fn}
    (h : At f s (site .build)) (arg : s.regs.get .rdi = f.stage) (invokeEq : a.cpu = invoke l f .build s)
    (run : a.Scheduled e tick v tr xs) (pub : Published a v)
    (ok : c.scalar = some d) (input : x = c.record d) (secret : a.key = c.key)
    (bytes : Same (stateAt (byteView a.cpu.mem) f.stage) (Init.stage c d)) :
    let t := execute RecordBuild.X86_64.leave v
    After f .build t ∧ Built c (t.regs.get .rax) (stateAt (byteView t.mem) f.stage) := by
  obtain ⟨ts,fields,more,obs,seen,_⟩ := run.1
  obtain ⟨_,⟨abi,platform⟩,_⟩ := seen.guarantees a.loans.resources
  have ptr : statePtr a.cpu = f.stage := by
    rw [invokeEq]
    exact arg
  have data := pub.result ok input secret (ptr.symm ▸ bytes)
  rw [ptr] at data
  refine ⟨?_,data⟩
  rw [invokeEq] at abi platform
  have dir := congrArg (fun z => z.2.2.2.2) platform
  have stack := abi.stack
  change (execute RecordBuild.X86_64.leave v).regs.get .rsp = s.regs.get .rsp - 8#64 + 8#64 at stack
  rw [h.stack,BitVec.sub_add_cancel] at stack
  exact ⟨⟨abi.live,dir.trans h.direction,stack,(abi.registers 0).trans h.config,
    (abi.registers 1).trans h.stage,(abi.registers 2).trans h.output⟩,abi.pc.trans (pushed l .build f s)⟩

end Discv5.Init.X86_64.Build
