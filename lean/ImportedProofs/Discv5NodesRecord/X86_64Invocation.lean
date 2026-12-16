import ImportedProofs.Discv5NodesRecord.X86_64Decision

namespace Discv5.NodesRecord.X86_64
open Discv5.OnAddNode (RecordAt extent apart opposite word_at window_base Target observeBytes observe_succ word64)
open Discv5.OnAddNode (Decoded decoder_decision)
open Discv5.OnAddNode.X86_64 (atBase)
open Discv5.OnAddNode.X86_64 (load64)
open X86 Discv5.Baseline
open Discv5.ENRDecode.X86_64
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.Baseline (Authority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted)
open Crypto.HMACSHA256.X86_64 (savedBase)

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

variable {mode : LinkLayout}

/-- Linker and memory grants, uniform in the data at the argument pointers.
    Record contents, the size word and the saved return PC are supplied by the caller. -/
structure Mapped (d : Deployment mode) (a : Authority) (t : Cpu) : Prop where
  image : loaded (chunks mode) d.base t
  code : CodeAuthority (chunks mode) d.base a
  reserve : ∀ off, off + 8 ≤ 48 → DataPermitted a ⟨true, savedBase t + BitVec.ofNat 64 off, 8⟩
  restore : ∀ off, off + 8 ≤ 56 → DataPermitted a ⟨false, savedBase t + BitVec.ofNat 64 off, 8⟩
  header : DataPermitted a ⟨false, d.scratch.base, 8⟩
  apart : ∀ i < 8, 48 ≤ (d.scratch.base + BitVec.ofNat 64 i - savedBase t).toNat
  zeroImage : loaded clearImage (clearBase d.base) t
  codeValid : (clearCode d.base).Valid
  linkValid : (clearLink t).Valid
  apartLink : (clearLink t).Disjoint (Region.mk d.output 3208)
  codeGranted : ∀ p, (clearCode d.base).Contains p → a.executable p ∧ canonical p = true
  outputGranted : ∀ p, (Region.mk d.output 3208).Contains p → a.writable p ∧ canonical p = true
  linkGranted : ∀ p, (clearLink t).Contains p → a.readable p ∧ a.writable p ∧ canonical p = true
  window : (savedWindow t).Valid
  separateOutput : (savedWindow t).Disjoint (Region.mk d.output 3208)
  separateLink : (savedWindow t).Disjoint (clearLink t)
  readable : DataPermitted a ⟨false, countAddress t, 8⟩
  outside : ∀ i < 8, let p := countAddress t + BitVec.ofNat 64 i
    ¬(Region.mk d.output 3208).Contains p ∧ ¬(clearLink t).Contains p ∧ 48 ≤ (p - savedBase t).toNat

structure DecodeLoad (l : Layout) (s : Cpu) (d : Deployment mode) where
  caller : Authority
  point : Authority
  verify : Authority
  clear : s.flags.df = false
  code : ∀ a, d.resident a → ¬l.workspace.Contains a ∧ ¬l.stack.Contains a
  canonicalReturn : canonical (sitePC s.rip 40) = true
  external : ExternalPC d.base mode caller d.sha d.keccak (sitePC s.rip 40)
  grants : DecoderGrants d.scope caller point verify
  mapped : ∀ t : Cpu, t.regs.get .rdi = d.encoded.base → t.regs.get .rsi = d.scratch.base →
    t.regs.get .rdx = d.output → t.regs.get .rsp = d.sp →
    (∀ a, d.resident a → t.mem.read a = s.mem.read a) → Mapped d caller t
  nested : ∀ (t : Cpu) (wire : ByteArray), t.rip = d.base → t.ms = none → t.flags.df = false →
    returnPC t = sitePC s.rip 40 → t.regs.get .rdi = d.encoded.base → t.regs.get .rsi = d.scratch.base →
    t.regs.get .rdx = d.output → t.regs.get .rsp = d.sp →
    (∀ a, d.resident a → t.mem.read a = s.mem.read a) → scratchCapacity t = d.scratch.bytes →
    Rlp.Layout.ByteListAt t.mem.read d.encoded 24 wire → CountRights d.base mode caller t wire →
    0 < wire.size ∧ wire.size ≤ 300 → DecoderContext d.base mode caller point verify d.sha d.keccak
      (shaRelocation mode) (keccakRelocation mode) t d.encoded.bytes 24 wire

variable {l : Layout} {desc : Descriptor l} {s u : Cpu}

theorem DecodeSite.outside (site : DecodeSite desc s u) (v : l.Valid) (h : HeaderEntry l s)
    (a : Address) (w : ¬l.workspace.Contains a) (k : ¬l.stack.Contains a) :
    u.mem.read a = s.mem.read a := by
  have save : ¬(stack s).Contains a := by
    rw [saved_region h]
    exact fun hit => k ((Layout.stack_partition v).1.2 a hit)
  exact (site.frame a (fun r => w ((Layout.record_inside v).2 a r))
    (fun hit => k ((Layout.stack_partition v).2.1.2 a hit))
    (fun d => w ((Layout.decoder_inside v).2 a d))).trans (local_outside h.save save)

theorem decoder_invocation (site : DecodeSite desc s u) (v : l.Valid) (h : HeaderEntry l s)
    (small : desc.wire.size ≤ 300) (loan : DecodeLoad l s (deployment l s mode)) :
    ∃ c : Invocation (deployment l s mode), c.cpu = u ∧ c.wire = desc.wire ∧ c.off = 24 ∧
      c.caller = loan.caller ∧ c.point = loan.point ∧ c.verify = loan.verify := by
  let d := deployment l s mode
  obtain ⟨space,input,work,dst,sp,df,cap,record⟩ := decoder_buffers site v h small loan.clear loan.code
  have same (a : Address) (hit : d.resident a) := site.outside v h a (loan.code a hit).1 (loan.code a hit).2
  have m := loan.mapped u input work dst sp same
  have ret : returnPC u = sitePC s.rip 40 := site.ret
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
  have count : CountRights d.base mode loan.caller u desc.wire := by
    refine ⟨zero,m.window,?_,m.separateLink,?_,m.readable,?_⟩
    · rw [out]; exact m.separateOutput
    · have eq : u.mem.readSize .q (l.record.base + 16#64) = BitVec.ofNat 64 desc.wire.size :=
        (load64 u.mem l.record.base 16).trans site.bytes.count
      rw [countAddress,show u.regs.get .rdi = l.record.base from site.input,eq,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    · rw [out]; exact m.outside
  refine ⟨⟨u,24,desc.wire,loan.caller,loan.point,loan.verify,space,input,work,dst,sp,df,cap,record,
    loan.grants,⟨gate,fun _ => count,fun _ => ?_⟩,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · exact loan.nested u desc.wire site.pc site.live df ret input work dst sp same cap record count
  · rw [ret]; exact loan.external

end Discv5.NodesRecord.X86_64
