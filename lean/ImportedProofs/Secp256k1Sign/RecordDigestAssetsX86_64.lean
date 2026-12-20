import ImportedProofs.Secp256k1Sign.RecordDigestPositionX86_64
import ImportedProofs.Secp256k1Sign.HashLoaderX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Address Authority Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlices_disjoint)
open Crypto.X86_64 (byteView)
open Discv5.Hash.X86_64 (Entry WrapperRegions scope originalInput writableStack digestOutput
  callerLink wrapperBytes shaBytes keccakBytes CallRelocation)
open Discv5.IDSign.X86_64 (HashResident hashResidentByte)
open private Discv5.IDSign.X86_64.hash_resident_copied from ImportedProofs.Secp256k1Sign.HashLoaderX86_64

set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

structure DigestAssets (a : Authority) (hash sha keccak work : Address) (sh kw : UInt32) (s : Cpu) : Prop where
  code : HashResident hash sha keccak sh kw s
  relocations : CallRelocation hash sha keccak sh kw
  wrapper : (wrapperBytes hash).Valid
  shaValid : (shaBytes sha).Valid
  keccakValid : (keccakBytes keccak).Valid
  text : ∀ q, hashResidentByte hash sha keccak q →
    canonical q = true ∧ a.readable q ∧ a.executable q ∧ ¬storage work 1992 56 q

variable {state work base sha keccak addr : Address} {l : LinkLayout} {x : Input}
    {sh kw : UInt32} {a : Authority} {i s : Cpu}

theorem DigestPosition.link_inside (pos : DigestPosition l base work x s)
    (room : SignSpace state work 1992) :
    (callerLink s).Valid ∧
      (∀ q, (callerLink s).Contains q → (stackRegion work 1992).Contains q) ∧
      (writableStack s).Disjoint (callerLink s) := by
  have low := room.available
  have addr : s.regs.get .rsp = work - 8#64 := pos.top
  rw [callerLink,writableStack,addr]
  refine ⟨stackRegion_valid work 8 (by omega),room.slice_below (offset := 0) (len := 8) (by decide),?_⟩
  rintro q ⟨left,right⟩
  obtain ⟨j,hj,eq⟩ := contains_offset left
  obtain ⟨k,hk,link⟩ := contains_offset right
  bv_omega

theorem DigestPosition.entry (pos : DigestPosition l base work x s)
    (room : SignSpace state work 1992) (grants : SignGrant a state work addr i)
    (images : DigestAssets a (hashPC l base) sha keccak work sh kw i)
    (kept : RecordBuild.Stable work 1992 56 (byteView i.mem) (byteView s.mem))
    (back : canonical (base + 187) = true) :
    Entry (hashPC l base) sha keccak sh kw s (content x).length a := by
  have sub := pos.inside room
  have limit := content_length pos.fits
  have src : originalInput s (content x).length = ⟨work+1408,(content x).length⟩ := by
    unfold originalInput
    rw [show s.regs.get .rdi = work + 1408 from pos.src]
  have dst : digestOutput s = messageRegion work := by
    unfold digestOutput
    rw [show s.regs.get .rdx = work + 1776 from pos.dst];rfl
  have extent := room.content_slice limit
  have sourceInside q (hit : (originalInput s (content x).length).Contains q) :=
    extent.2 q (src ▸ hit)
  have outInside q (hit : (digestOutput s).Contains q) :=
    room.message_inside q (dst ▸ hit)
  obtain ⟨valid,link,separate⟩ := pos.link_inside room
  have workSep : (writableStack s).Disjoint (digestOutput s) :=
    fun q hit => room.lower_workspace _ ⟨sub q hit.1,outInside q hit.2⟩
  have srcSep : (originalInput s (content x).length).Disjoint (digestOutput s) := by
    rw [src,dst]
    exact regionSlices_disjoint _ 1408 (content x).length 1776 32 room.workspace_valid
      (by omega) (by change 1776+32 ≤ 2112;decide)
  let grant := scope s (content x).length (hashPC l base) sha keccak
  have allowed (q : Val) (hit : grant.protected q) : canonical q = true ∧ a.readable q := by
    rcases hit with (source | slot | code) | stack | digest
    · exact grants.bufferRead.grant _ (sourceInside _ source)
    · exact grants.lowerRead.grant _ (link _ slot)
    · exact ⟨(images.text q code).1,(images.text q code).2.1⟩
    · exact grants.lowerRead.grant _ (sub _ stack)
    · exact grants.bufferRead.grant _ (outInside _ digest)
  have low : 904 ≤ (s.regs.get .rsp).toNat := by
    change 904 ≤ s.regs.rsp.toNat
    rw [pos.top]
    have := room.available
    bv_omega
  have aligned : (s.regs.get .rsp).toNat % 16 = 8 := by
    change s.regs.rsp.toNat % 16 = 8
    rw [pos.top,BitVec.toNat_sub_of_le (by change 8 ≤ work.toNat;have := room.available;omega)]
    change (work.toNat - 8) % 16 = 8
    have := room.available
    have := room.aligned
    omega
  have geometry : WrapperRegions (hashPC l base) sha keccak s (content x).length := by
    refine ⟨low,valid,aligned,by rw [src];exact extent.1,by rw [dst];exact room.message_valid,
      images.wrapper,images.shaValid,images.keccakValid,?_,workSep,fun q hit => (allowed q hit).1⟩
    rintro q (stack | digest) (input | slot | code)
    · exact room.lower_workspace _ ⟨sub _ stack,sourceInside _ input⟩
    · exact separate _ ⟨stack,slot⟩
    · exact (images.text _ code).2.2.2 (.inl (sub _ stack))
    · exact srcSep _ ⟨input,digest⟩
    · exact room.lower_workspace _ ⟨link _ slot,outInside _ digest⟩
    · obtain ⟨j,hj,eq⟩ := contains_offset (outInside _ digest)
      exact (images.text _ code).2.2.2 (.inr ⟨j,by omega,eq⟩)
  have code : HashResident (hashPC l base) sha keccak sh kw s :=
    Discv5.IDSign.X86_64.hash_resident_copied images.code images.wrapper images.shaValid images.keccakValid
      (fun q hit => Crypto.ARM64.Imported.read8_of_cell _ (kept.outside _ (images.text q hit).2.2.2))
  refine ⟨geometry,pos.live,pos.atPC,pos.forward,?_,limit,by rw [pos.link];exact back,
    code.wrapper,images.relocations,code.shaCode,code.keccakCode,code.keccakTable,
    fun q hit => (allowed q hit).2,?_,fun q hit => (images.text q (.inl hit)).2.2.1,
    fun q hit => (images.text q (.inr (.inl hit))).2.2.1,
    fun q hit => (images.text q (.inr (.inr hit))).2.2.1⟩
  · change s.regs.rsi = _
    rw [← pos.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rintro q (stack | digest)
    · exact (grants.lowerWrite.grant _ (sub _ stack)).2
    · exact (grants.bufferWrite.grant _ (outInside _ digest)).2

end Discv5.RecordBuild.X86_64
