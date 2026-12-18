import ImportedProofs.Discv5OnHandshake.X86_64OpenPointers
import ImportedProofs.Discv5OnMessagePacket.ChildStack

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.Reference
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.HMACSHA256 (EncodedByteList regionSlice stackRegion regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.AES128GCMAE.X86_64 (ReadRegion WriteRegion wrapperOutputCapacity)
open Crypto.AES128CTR.X86_64 (CtrLiteralsLoaded CtrLiteralsAuthority canonicalSpan
  literalsOffset literals literalRegion)
open Crypto.Keccak256 (byteLength)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open OnMessagePacket (stack_slice)
open Discv5.OnHandshake (readKey Encrypted inbound decodedHeader keyArea packetList Decoded
  decrypt_regions no_overlap stack_output)
open SendMessage (Layout)
open Crypto.X86_64 (byteView_read64)

set_option maxRecDepth 42000
set_option maxHeartbeats 2900000

/-- Deployment, executable rights, and grants on caller-owned physical regions.
    Matching, capacity, argument layout and all data separation follow below. -/
structure HandshakeOpenHost (base copy gcm : Val) (copyWord gcmWord : UInt32) (authority : Authority) (s : Cpu)
    (l : Layout) (packet : ByteList) : Prop where
  relocation : CallRelocation base copy gcm copyWord gcmWord
  nativeLoaded : imageLoaded base s.mem copyWord gcmWord
  copyLoaded : Discv5.Copy.X86_64.ImageLoaded copy s.mem
  gcmLoaded : Crypto.AES128GCMAD.X86_64.ImagesLoaded gcm s
  aesLiterals : CtrLiteralsLoaded (Crypto.AES128GCMAD.X86_64.aesBase gcm) s.mem
  aesSpan : canonicalSpan (Crypto.AES128GCMAD.X86_64.aesBase gcm) (literalsOffset + literals.size)
  aesLiteralRights : CtrLiteralsAuthority (Crypto.AES128GCMAD.X86_64.aesBase gcm) authority
  codeRights : CodeAuthority (chunks copyWord gcmWord) base authority
  copyRights : CodeAuthority copyChunks copy authority
  gcmRights : Crypto.AES128GCMAD.X86_64.ImagesAllowed gcm authority
  codeValid : (wrapperCode base).Valid
  copyValid : (copyCode copy).Valid
  copyWrapper : (copyCode copy).Disjoint (wrapperCode base)
  gcmValid : ∀ image, (Crypto.AES128GCMAD.X86_64.imageRegion gcm image).Valid

  headerAccess : ReadRegion authority (decodedHeader l)
  keyAccess : ReadRegion authority (keyArea l)
  packetAccess : ReadRegion authority (inbound l)
  messageAccess : WriteRegion authority l.plaintext
  stackAccess : WriteRegion authority (wrapperStack s)
  returnAccess : ReadRegion authority (callerReturn s)
  apart : ∀ p, ((wrapperStack s).Contains p ∨ l.plaintext.Contains p) →
    ¬ ((callerReturn s).Contains p ∨ (wrapperCode base).Contains p ∨ (copyCode copy).Contains p ∨
      (literalRegion (Crypto.AES128GCMAD.X86_64.aesBase gcm)).Contains p ∨
      ∃ image, (Crypto.AES128GCMAD.X86_64.imageRegion gcm image).Contains p)
  scopeRights : ScopedAuthority (parentScope base copy gcm s packet 1304) authority

theorem handshake_open_entry (base copy gcm : Val) (copyWord gcmWord : UInt32) (authority : Authority) (s : Cpu)
    {l : Layout} {i : OnHandshake.Input} {d : SendMessage.Input} {k : SessionKeys} {off : Nat}
    (valid : l.Valid d) (arch : l.isa = .x86_64)
    (decoded : Decoded i)
    (data : Encrypted l i off k (byteView s.mem))
    (pc : s.rip = base)
    (live : s.ms = none) (df : s.flags.df = false)
    (sp : s.regs.rsp = l.sp - 64#64)
    (aligned : s.regs.rsp.toNat % 16 = 8)
    (returnOk : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (head : s.regs.rdi = (decodedHeader l).base)
    (key : s.regs.rsi = (keyArea l).base)
    (source : s.regs.rdx = (inbound l).base)
    (out : s.regs.rcx = l.plaintext.base)
    (host : HandshakeOpenHost base copy gcm copyWord gcmWord authority s l (packetList i off)) :
    Entry base copy gcm copyWord gcmWord authority s (packetList i off) i.header (readKey k) 1304 := by
  have buf := decrypt_regions valid
  obtain ⟨space,reserved⟩ := stack_slice valid s.regs.rsp 64 2912 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) sp
  have h : headerBuffer s = decodedHeader l := by rw [headerBuffer,head]; rfl
  have r : keyBuffer s = keyArea l := by rw [keyBuffer,key]; rfl
  have p : packetBuffer s (packetList i off) = inbound l := by
    rw [packetBuffer,source]; rfl
  have m : messageBuffer s 1304 = l.plaintext := by rw [messageBuffer,out]; rfl
  refine ⟨pc,
    live,
    df,
    host.relocation,
    host.nativeLoaded,
    host.copyLoaded,
    host.gcmLoaded,
    host.aesLiterals,
    host.aesSpan,
    host.aesLiteralRights,
    host.codeRights,
    host.copyRights,
    host.gcmRights,
    host.codeValid,
    host.copyValid,
    host.copyWrapper,
    host.gcmValid,
    decoded.matching,
    data.layout,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    host.stackAccess,
    host.returnAccess,
    ?_,
    by decide,
    ?_,
    space,
    aligned,
    returnOk,
    ?_,
    ?_,
    host.scopeRights⟩
  · rw [source]
    exact data.packet
  · rw [head]
    exact data.aad
  · rw [key]
    exact data.key
  · rw [head]
    exact data.nonce
  · rw [h]; exact host.headerAccess
  · rw [r]; exact host.keyAccess
  · rw [p]; exact host.packetAccess
  · rw [m]; exact host.messageAccess
  · rw [out,byteView_read64,data.capacity]
    rfl
  · intro reg member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · change (s.regs.rdi).toNat % 8 = 0
      rw [head]
      exact buf.headAlign.2
    · change (s.regs.rsi).toNat % 8 = 0
      rw [key]
      exact buf.keyAlign.2
    · change (s.regs.rdx).toNat % 8 = 0
      rw [source]
      exact buf.sourceAlign.2
    · change (s.regs.rcx).toNat % 8 = 0
      rw [out]
      exact buf.destAlign.2
  · rw [m]
    exact stack_output valid buf reserved
  · intro q write shared
    change (wrapperStack s).Contains q ∨ (messageBuffer s 1304).Contains q at write
    rw [m] at write
    have apart := no_overlap valid buf (stack := wrapperStack s) reserved.2 write
    rcases shared with header | secret | input | rest
    · rw [h] at header
      exact apart (.inl header)
    · rw [r] at secret
      exact apart (.inr (.inl secret))
    · rw [p] at input
      exact apart (.inr (.inr input))
    · exact host.apart _ write rest

end Discv5.MessageDecrypt.X86_64
