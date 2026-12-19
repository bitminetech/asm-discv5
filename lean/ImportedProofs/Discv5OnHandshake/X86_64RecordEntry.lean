import ImportedProofs.Discv5OnHandshake.X86_64RecordBuffers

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

structure RecordHost (l : Layout) (base : Word) (d : Deployment mode) (u : Cpu) where
  caller : Authority
  point : Authority
  verify : Authority
  code : ∀ a, d.resident a → ¬l.scratch.Contains a ∧ ¬l.stack.Contains a
  canonicalReturn : canonical (sitePC base (resumeSite .decode)) = true
  external : ExternalPC d.base mode caller d.sha d.keccak (sitePC base (resumeSite .decode))
  grants : DecoderGrants d.scope caller point verify
  mapped : Mapped d caller u
  nested : ∀ (t : Cpu) (wire : ByteArray), t.rip = d.base → t.ms = none → t.flags.df = false →
    returnPC t = sitePC base (resumeSite .decode) → t.regs.get .rdi = d.encoded.base → t.regs.get .rsi = d.scratch.base →
    t.regs.get .rdx = d.output → t.regs.get .rsp = d.sp →
    (∀ a, d.resident a → t.mem.read a = u.mem.read a) → scratchCapacity t = d.scratch.bytes →
    Rlp.Layout.ByteListAt t.mem.read d.encoded 24 wire → CountRights d.base mode caller t wire →
    0 < wire.size ∧ wire.size ≤ 300 → DecoderContext d.base mode caller point verify d.sha d.keccak
      (shaRelocation mode) (keccakRelocation mode) t d.encoded.bytes 24 wire

theorem record_invocation (site : AtChild base l q .decode u) (v : l.Valid msg)
    (work : q.work = l.scratch.base) (dec : Decoded i)
    (rawAt : EmbeddedAt l i (byteView u.mem))
    (header : (byteView u.mem).read64 (arena l).base = 10240)
    (loan : RecordHost l base (deployment l base mode) u) :
    ∃ c : Invocation (deployment l base mode), c.cpu = u ∧ c.wire = i.record ∧ c.off = 24 ∧
      c.caller = loan.caller ∧ c.point = loan.point ∧ c.verify = loan.verify := by
  have small := dec.record_size.2
  let d := deployment l base mode
  obtain ⟨space,input,work,dst,sp,df,cap,record⟩ := decoder_buffers site v work dec rawAt header loan.code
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
  have count : CountRights d.base mode loan.caller u i.record := by
    refine ⟨zero,m.window,?_,m.separateLink,?_,m.readable,?_⟩
    · rw [out]; exact m.separateOutput
    · have eq : u.mem.readSize .q ((embedded l).base + 16#64) = BitVec.ofNat 64 i.record.size :=
        (load64 u.mem (embedded l).base 16).trans rawAt.count
      rw [countAddress,show u.regs.get .rdi = (embedded l).base from input,eq,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    · rw [out]; exact m.outside
  refine ⟨⟨u,24,i.record,loan.caller,loan.point,loan.verify,space,input,work,dst,sp,df,cap,record,
    loan.grants,⟨gate,fun _ => count,fun _ => ?_⟩,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact loan.nested u i.record site.pc site.live df ret input work dst sp (fun _ _ => rfl) cap record count
  · rw [ret]; exact loan.external

end Discv5.OnHandshake.X86_64
