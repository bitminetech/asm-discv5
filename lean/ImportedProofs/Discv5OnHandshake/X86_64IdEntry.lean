import ImportedProofs.Discv5OnHandshake.Identity
import ImportedProofs.Discv5OnHandshake.X86_64Back
import Equal.Discv5ByteEqualX86_64
import ImportedProofs.Discv5PacketEncode.X86_64Platform

namespace Discv5.OnHandshake.X86_64
open SendMessage (Layout)
open ENRDecode (CheckedRecord)
open Discv5.Model.ByteEqual.X86_64
open Discv5.Requirements.ByteEqual.X86_64
open PacketEncode.X86_64 (fixedRegs)
open X86
open Crypto.X86_64 (byteView)

set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {r : CheckedRecord} {s t : Cpu} {g : Authority}

structure IdHost (g : Authority) (l : Layout) (s : Cpu) : Prop where
  loaded : Model.ByteEqual.X86_64.ImageLoaded s.rip s.mem
  valid : (codeExtent s).Valid
  code : Executable g (codeExtent s)
  read : ∀ a, l.scratch.Contains a ∨ l.stack.Contains a → g.read a ∧ canonical a = true
  canonicalRet : canonical (returnPC s) = true
  executable : g.exec (returnPC s)
  outside : ∀ site : Fin 14, returnPC s ≠ Model.ByteEqual.X86_64.sitePC s.rip site

theorem id_args (call : AtChild base l q .equal s) (work : q.work = l.scratch.base) :
    left s = l.scratch.base+2264 ∧ right s = l.scratch.base+176 ∧ count s = 32 := by
  have a := call.args.2
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true,work] at a
  refine ⟨a.1,a.2.1,?_⟩
  exact congrArg BitVec.toNat a.2.2

theorem id_value (call : AtChild base l q .equal s) (work : q.work = l.scratch.base)
    (pair : IdPair l i r (byteView s.mem)) : referenceResult s = identityBit i r := by
  obtain ⟨one,two,n⟩ := id_args call work
  rw [referenceResult,one,two,n]
  exact pair.compare

theorem id_entry (v : l.Valid d) (arch : l.isa = .x86_64) (call : AtChild base l q .equal s)
    (work : q.work = l.scratch.base) (host : IdHost g l s) : Entry g s := by
  obtain ⟨one,two,n⟩ := id_args call work
  have a := identity_area v
  have b := (put_areas v).id
  have lv : (leftExtent s).Valid := by rw [leftExtent,one,n]; exact a.1
  have rv : (rightExtent s).Valid := by rw [rightExtent,two,n]; exact b.1
  have stackLoan := link_region v arch
  rw [← call.sp] at stackLoan
  refine ⟨host.loaded,host.valid,host.code,call.live,lv,rv,?_,?_,stackLoan.1,
    fun x h => host.read x (.inr (stackLoan.2 x h)),?_,call.forward,
    host.canonicalRet,host.executable,host.outside⟩
  · rw [leftExtent,one,n]
    exact fun x h => host.read x (.inl (a.2 x h))
  · rw [rightExtent,two,n]
    exact fun x h => host.read x (.inl (b.2 x h))
  · rw [Requirements.ByteEqual.X86_64.stack,call.sp]
    exact call.aligned

end Discv5.OnHandshake.X86_64
