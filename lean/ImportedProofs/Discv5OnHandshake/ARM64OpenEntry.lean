import ImportedProofs.Discv5OnHandshake.ARM64OpenPointers
import ImportedProofs.Discv5OnMessagePacket.ChildStack

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.Reference
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside stackRegion_valid EncodedByteList)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open OnMessagePacket (stack_slice)
open Discv5.OnHandshake (readKey Encrypted inbound decodedHeader keyArea packetList Decoded
  decrypt_regions no_overlap stack_output)
open SendMessage (Layout)

set_option maxRecDepth 42000
set_option maxHeartbeats 2900000

/-- Deployment, executable rights, and grants on caller-owned physical regions.
    Matching, capacity, argument layout and all data separation follow below. -/
structure HandshakeOpenHost (base copy gcm : BitVec 64) (calls : CallWords) (s : State)
    (l : Layout) : Prop where
  relocations : CallRelocation base copy gcm calls
  wrapperImage : (program base calls).CodeLoaded s.mem
  copyProgram : (Discv5.Copy.ARM64.program copy).CodeLoaded s.mem
  copyValid : (⟨copy, 48⟩ : Region).Valid
  copyWrapper : (⟨copy, 48⟩ : Region).Disjoint ⟨base, 200⟩
  copyImage : Discv5.Copy.ARM64.ImageLoaded copy s.mem
  openImages : Crypto.AES128GCMAD.ARM64.CodeLoaded gcm s.mem

  headerAccess : Readable s.mem (decodedHeader l)
  keyAccess : Readable s.mem (keyArea l)
  packetAccess : Readable s.mem (inbound l)
  messageAccess : Writable s.mem l.plaintext
  stackAccess : Writable s.mem (wrapperStack s)
  apart : ∀ p, ((wrapperStack s).Contains p ∨ l.plaintext.Contains p) →
    ¬ (parentCode base copy gcm p)

theorem handshake_open_entry (base copy gcm : BitVec 64) (calls : CallWords) (s : State)
    {l : Layout} {i : OnHandshake.Input} {d : SendMessage.Input} {k : SessionKeys} {off : Nat}
    (valid : l.Valid d) (arch : l.isa = .arm64)
    (decoded : Decoded i)
    (data : Encrypted l i off k s.mem)
    (pc : s.pc = base)
    (live : s.status = .Running)
    (sp : s.sp = l.sp - 96#64)
    (aligned : s.sp.toNat % 16 = 0)
    (returnOk : (s.readReg64 .lr).toNat % 4 = 0)
    (head : s.readReg64 .x0 = (decodedHeader l).base)
    (key : s.readReg64 .x1 = (keyArea l).base)
    (source : s.readReg64 .x2 = (inbound l).base)
    (out : s.readReg64 .x3 = l.plaintext.base)
    (host : HandshakeOpenHost base copy gcm calls s l) :
    Entry base copy gcm calls s (packetList i off) i.header (readKey k) 1304 := by
  have buf := decrypt_regions valid
  obtain ⟨space,reserved⟩ := stack_slice valid s.sp 96 2944 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) sp
  have h : headerBuffer s = decodedHeader l := by rw [headerBuffer,head]; rfl
  have r : keyBuffer s = keyArea l := by rw [keyBuffer,key]; rfl
  have p : packetBuffer s (packetList i off).size = inbound l := by
    rw [packetBuffer,source]; rfl
  have m : messageBuffer s 1304 = l.plaintext := by rw [messageBuffer,out]; rfl
  refine ⟨pc,
    live,
    host.relocations,
    host.wrapperImage,
    host.copyProgram,
    host.copyValid,
    host.copyWrapper,
    host.copyImage,
    host.openImages,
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
    ?_,
    by decide,
    ?_,
    space,
    aligned,
    returnOk,
    ?_,
    ?_⟩
  · rw [p]
    exact data.packet
  · rw [h]
    exact data.aad
  · rw [r]
    exact data.key
  · rw [h]
    exact data.nonce
  · rw [h]; exact host.headerAccess
  · rw [r]; exact host.keyAccess
  · rw [p]; exact host.packetAccess
  · rw [m]; exact host.messageAccess
  · rw [m,data.capacity]
    rfl
  · intro reg member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · rw [head]
      exact buf.headAlign.2
    · rw [key]
      exact buf.keyAlign.2
    · rw [source]
      exact buf.sourceAlign.2
    · rw [out]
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

end Discv5.MessageDecrypt.ARM64
