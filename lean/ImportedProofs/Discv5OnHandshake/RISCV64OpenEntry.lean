import ImportedProofs.Discv5OnHandshake.RISCV64OpenPointers
import ImportedProofs.Discv5OnMessagePacket.ChildStack

namespace Discv5.MessageDecrypt.RISCV64

open LeanRV64D
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Baseline (Region BorrowScope)
open Crypto.Reference (AES128Key ByteList)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid regionSlice_inside EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.AES128GCMAD.RISCV64 (Readable Writable constantRegion aesBase hashBase cipherRegion hashRegion)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded)
open Crypto.Keccak256 (byteLength)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerPlatform VirtualState NativeEffects)
open Crypto.RISCV64.SailPort (RegisterMachine SystemRegistersAgree)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement codeRegion)
open Discv5.Random.RISCV64 (CopyRegionGrant)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open OnMessagePacket (stack_slice)
open Discv5.OnHandshake (readKey Encrypted inbound decodedHeader keyArea packetList Decoded
  decrypt_regions no_overlap stack_output)
open SendMessage (Layout)

set_option maxRecDepth 42000
set_option maxHeartbeats 2900000

/-- Deployment, executable rights, and grants on caller-owned physical regions.
    Matching, capacity, argument layout and all data separation follow below. -/
structure HandshakeOpenHost (linked : LinkedImage) (s : CPU)
    (l : Layout) (packet : ByteList) : Prop where
  loaded : WrapperLoaded linked (wrappedAddress linked) s.mem
  executable : s.mem.canExec (wrappedAddress linked) extent = true
  gcmLoaded : Crypto.AES128GCMAD.RISCV64.Code (gcmBase linked) s
  hashLoaded : AES128GHASH.RV64.loaded (hashBase (gcmBase linked)) s
  cipherLoaded : CtrCodeLoaded (aesBase (gcmBase linked)) s.mem
  literalsLoaded : CtrLiteralsLoaded (aesBase (gcmBase linked)) s.mem
  gcmExec : s.mem.canExec (gcmBase linked)
    (byteLength Crypto.AES128GCMAD.RISCV64.instructions + 2) = true
  hashExec : s.mem.canExec (hashBase (gcmBase linked))
    (byteLength AES128GHASH.RV64.imageBytes + 2) = true
  cipherExec : ∀ r : CtrRoutine,
    s.mem.canExec (r.address (aesBase (gcmBase linked))) (byteLength r.bytes + 2) = true
  constantAccess : Readable s.mem (constantRegion (aesBase (gcmBase linked)))
  constantAligned : (constantRegion (aesBase (gcmBase linked))).base.toNat % 8 = 2

  headerAccess : Readable s.mem (decodedHeader l)
  keyAccess : Readable s.mem (keyArea l)
  packetAccess : Readable s.mem (inbound l)
  messageAccess : Writable s.mem l.plaintext
  stackAccess : Writable s.mem (wrapperStack s)
  apart : ∀ p, ((wrapperStack s).Contains p ∨ l.plaintext.Contains p) →
    ¬ ((wrapperCode linked).Contains p ∨ (codeRegion (destination linked .copy)).Contains p ∨
      gcmCode (gcmBase linked) p)
  rights : ScopedPermissions (parentScope linked s packet 1304) s.mem

theorem handshake_open_entry (linked : LinkedImage) (s : CPU)
    {l : Layout} {i : OnHandshake.Input} {d : SendMessage.Input} {k : SessionKeys} {off : Nat}
    (valid : l.Valid d) (arch : l.isa = .riscv64)
    (decoded : Decoded i)
    (data : Encrypted l i off k s.mem)
    (pc : s.pc = wrappedAddress linked)
    (sp : (s.reg 2) = l.sp - 112#64)
    (aligned : (s.reg 2).toNat % 16 = 0)
    (returnOk : (s.reg 1).toNat % 2 = 0)
    (head : s.reg 10 = (decodedHeader l).base)
    (key : s.reg 11 = (keyArea l).base)
    (source : s.reg 12 = (inbound l).base)
    (out : s.reg 13 = l.plaintext.base)
    (host : HandshakeOpenHost linked s l (packetList i off)) :
    ParentEntry linked s (packetList i off) i.header (readKey k) 1304 := by
  have buf := decrypt_regions valid
  obtain ⟨space,reserved⟩ := stack_slice valid (s.reg 2) 112 3024 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) sp
  have h : headerBuffer s = decodedHeader l := by rw [headerBuffer,head]; rfl
  have r : keyBuffer s = keyArea l := by rw [keyBuffer,key]; rfl
  have p : packetBuffer s (packetList i off) = inbound l := by
    rw [packetBuffer,source]; rfl
  have m : messageBuffer s 1304 = l.plaintext := by rw [messageBuffer,out]; rfl
  refine ⟨pc,
    host.loaded,
    host.executable,
    host.gcmLoaded,
    host.hashLoaded,
    host.cipherLoaded,
    host.literalsLoaded,
    host.gcmExec,
    host.hashExec,
    host.cipherExec,
    host.constantAccess,
    host.constantAligned,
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
    ?_,
    host.rights⟩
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
    · change (s.reg 10).toNat % 8 = 0
      rw [head]
      exact buf.headAlign.2
    · change (s.reg 11).toNat % 8 = 0
      rw [key]
      exact buf.keyAlign.2
    · change (s.reg 12).toNat % 8 = 0
      rw [source]
      exact buf.sourceAlign.2
    · change (s.reg 13).toNat % 8 = 0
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

end Discv5.MessageDecrypt.RISCV64
