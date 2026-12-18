import ImportedProofs.Discv5OnHandshake.Identity
import ImportedProofs.Discv5OnHandshake.ARM64Back
import Equal.Discv5ByteEqualARM64
import ImportedProofs.Discv5PacketEncode.ARM64Platform

namespace Discv5.OnHandshake.ARM64
open SendMessage (Layout)
open ENRDecode (CheckedRecord)
open Discv5.Model.ByteEqual.ARM64
open Discv5.Requirements.ByteEqual.ARM64
open PacketEncode.ARM64 (fixedRegs)
open Arm64

set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {r : CheckedRecord} {s t : State}

structure IdHost (l : Layout) (s : State) : Prop where
  loaded : Model.ByteEqual.ARM64.ImageLoaded s.pc s.mem
  valid : (codeExtent s).Valid
  read : ∀ a, l.scratch.Contains a → s.mem.canRead a 1 = true
  aligned : (returnPC s).toNat % 4 = 0
  executable : s.mem.canExec (returnPC s) 4 = true
  outside : ∀ site : Fin 11, returnPC s ≠ s.pc + BitVec.ofNat 64 (4 * site.val)

theorem id_args (call : AtChild base l q .equal s) (work : q.work = l.scratch.base) :
    left s = l.scratch.base+2264 ∧ right s = l.scratch.base+176 ∧ count s = 32 := by
  have a := call.args.2
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true,work] at a
  refine ⟨a.1,a.2.1,?_⟩
  exact congrArg BitVec.toNat a.2.2

theorem id_value (call : AtChild base l q .equal s) (work : q.work = l.scratch.base)
    (pair : IdPair l i r s.mem) : referenceResult s = identityBit i r := by
  obtain ⟨one,two,n⟩ := id_args call work
  rw [referenceResult,one,two,n]
  exact pair.compare

theorem id_entry (v : l.Valid d) (call : AtChild base l q .equal s)
    (work : q.work = l.scratch.base) (host : IdHost l s) : Entry s := by
  obtain ⟨one,two,n⟩ := id_args call work
  have a := identity_area v
  have b := (put_areas v).id
  have lv : (leftExtent s).Valid := by rw [leftExtent,one,n]; exact a.1
  have rv : (rightExtent s).Valid := by rw [rightExtent,two,n]; exact b.1
  refine ⟨host.loaded,host.valid,call.live,lv,rv,?_,?_,by rw [call.sp]; exact call.aligned,
    host.aligned,host.executable,host.outside⟩
  · rw [one,n]
    exact fun j h => host.read _ (put_inside a j h)
  · rw [two,n]
    exact fun j h => host.read _ (put_inside b j h)

end Discv5.OnHandshake.ARM64
