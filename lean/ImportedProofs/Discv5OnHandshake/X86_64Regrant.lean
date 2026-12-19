import ImportedProofs.Discv5OnHandshake.X86_64RecordReports

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.ENRDecode.X86_64
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.Baseline (Authority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted)
open Crypto.HMACSHA256.X86_64 (savedBase)

open SendMessage (Layout)
open OnMessagePacket (childArea callSP)
open OnAddNode.X86_64 (Mapped load64)
open Crypto.X86_64 (byteView)
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

variable {base : Word} {l : Layout} {msg : SendMessage.Input} {q : Pointers}
  {i : Input} {u : Cpu} {mode : LinkLayout}

theorem regrant (site : AtChild base l q .decode u)
    (x : Invocation (deployment l base mode)) (cpu : x.cpu = u) (off : x.off = 24)
    (loan : RecordHost l base (deployment l base mode) u) :
    ∃ y : Invocation (deployment l base mode), y.cpu = u ∧
      y.caller = loan.caller ∧ y.point = loan.point ∧ y.verify = loan.verify := by
  let d := deployment l base mode
  have space := x.storage
  have input := x.input
  have work := x.work
  have dst := x.dst
  have sp := x.stack
  have df := x.forward
  have cap := x.header
  have record := x.encoded
  have countWord := (x.entry.count (by rw [x.header]; exact Nat.le_refl 10240)).count
  rw [off] at record
  rw [cpu] at input work dst sp df cap record countWord
  have m := loan.mapped
  have ret : returnPC u = sitePC base (resumeSite .decode) := site.link
  have gate : EntryRights d.base mode loan.caller u :=
    ⟨site.pc,site.live,by rw [ret]; exact loan.canonicalReturn,m.image,m.code,m.reserve,m.restore,
     by rw [work]; exact m.header,by rw [work]; exact m.apart⟩
  have out : clearOutput u = Region.mk d.output 3208 := by rw [clearOutput,dst]
  have zero : ClearRights d.base mode loan.caller u := by
    refine ⟨gate,df,?_,m.zeroImage,m.codeValid,?_,m.linkValid,?_,m.codeGranted,?_,m.linkGranted⟩
    · rw [sp]; exact space.alignStack
    · rw [out]; exact space.outputValid
    · rw [out]; exact m.apartLink
    · rw [out]; exact m.outputGranted
  have count : CountRights d.base mode loan.caller u x.wire := by
    refine ⟨zero,m.window,?_,m.separateLink,?_,m.readable,?_⟩
    · rw [out]; exact m.separateOutput
    · exact countWord
    · rw [out]; exact m.outside
  refine ⟨⟨u,24,x.wire,loan.caller,loan.point,loan.verify,space,input,work,dst,sp,df,cap,record,
    loan.grants,⟨gate,fun _ => count,fun _ => ?_⟩,?_⟩,rfl,rfl,rfl,rfl⟩
  · exact loan.nested u x.wire site.pc site.live df ret input work dst sp (fun _ _ => rfl) cap record count
  · rw [ret]; exact loan.external

end Discv5.OnHandshake.X86_64
