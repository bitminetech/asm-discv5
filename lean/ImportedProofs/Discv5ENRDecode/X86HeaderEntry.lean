import ImportedProofs.Discv5ENRDecode.X86HeaderImage

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

variable {prev : Option Record} {flags : Val}

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64 (Observation readBytes)
open Crypto.X86_64 (Event)
open EthLib.Networking.Enr (Enr)

variable {sig : Record} {src dst : Val} {events : List Observation} {record : Enr} {point : ByteArray}

open Discv5.Bucket.X86_64 (offset_in)
open Discv5.RLPHeader.X86_64 (Access Entry ImageLoaded continuation code output result returnSlot)
open Discv5.RLPHeader (ValidBase reference_bound ethlibReference ethlibReference_eq)
variable {obs : List Access}

def headerChild (base : Val) (layout : LinkLayout) (t : Cpu) := Edge.header.enter layout base t

theorem HeaderMapping.enter (m : HeaderMapping base layout a s)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (r : ParseRegisters s t) (pc : t.rip = base + 1061#64) :
    LinkedReplay (family base layout) a t (edgeTrace .header layout t) (headerChild base layout t) := by
  apply Edge.header.replay pc r.live img.parent ctx.mapping.code
  · rw [r.push]
    rintro _ ⟨i, hi, rfl⟩
    have grant := ctx.mapping.linkGranted _ (offset_in ctx.mapping.linkValid hi)
    exact ⟨grant.2.2, grant.2.1⟩
  · have initial := (m.granted _ (offset_in m.valid (i := 0) (by change 0 < 70; decide))).2
    simpa [headerCode, headerBase, Edge.destinationOffset] using initial

theorem WorkBuffer.content_valid (w : WorkBuffer base a s off wire) (size : n ≤ 9) :
    (contentPtr s).toNat + n < 2^64 := by
  have room : (s.regs.get .rsi).toNat + 480 ≤ 2^64 := w.valid
  rw [contentPtr, workPtr, BitVec.toNat_add, BitVec.toNat_ofNat]
  have less := Nat.mod_le ((s.regs.get .rsi).toNat + 72 % 2^64) (2^64)
  omega

theorem HeaderMapping.entry (m : HeaderMapping base layout a s)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (r : ParseRegisters s t) (pc : t.rip = base + 1061#64)
    (w : WorkBuffer base a s off wire) (ready : ContentReady s t wire rows)
    (image : loaded headerImage (headerBase base) t) :
    Entry (headerGrants a) (headerChild base layout t) := by
  let c := headerChild base layout t
  have addr : c.rip = headerBase base := rfl
  have sp : c.regs.rsp = callSlot s := r.push
  have back := ctx.mapping.code.code 1066 (by rw [size_eq]; decide)
  have stack : returnSlot c = clearLink s := by rw [returnSlot, sp]; rfl
  have region : Discv5.RLPHeader.X86_64.code c = headerCode base := by rw [Discv5.RLPHeader.X86_64.code, addr]; rfl
  have link : continuation c = base + 1066#64 := Edge.header.link _ _ _
  have destination : output c = ⟨contentPtr s, (result c).length⟩ := by
    rw [output, show c.regs.rdi = contentPtr s from ready.destination]
  have size : (result c).length ≤ 9 := reference_bound _ _
  have inside (q : Val) (hit : (output c).Contains q) : (workspace s).Contains q := by
    rw [destination] at hit
    exact w.contains (j := 72) (by omega) hit
  have canonicalAt (i : Nat) (fit : i < 70) : canonical (c.rip + BitVec.ofNat 64 i) = true := by
    rw [addr]; exact (m.granted _ (offset_in m.valid fit)).2
  refine ⟨r.live, ?_, .inr ready.tag, ?_, ?_, ?_, ?_, ?_, ?_, ?_, r.forward, ?_,
    canonicalAt 16 (by decide), canonicalAt 46 (by decide), link.symm ▸ back.1, ?_, ?_, ?_, ?_, ?_⟩
  · change ImageLoaded c.rip c.mem
    rw [addr]
    exact header_loaded ((m.enter ctx img r pc).keeps_code (m.authority ctx.mapping.toClearRights) image)
  · rw [region]; exact m.valid
  · rw [destination]; exact Nat.le_of_lt (w.content_valid size)
  · rw [destination]; exact w.content_valid size
  · rw [stack]; exact ctx.mapping.linkValid
  · rw [region]; exact fun q h hit => m.work q h (inside q hit)
  · rw [stack]; exact fun q h hit => w.link q h (inside q hit)
  · rw [sp, callSlot, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide), Nat.add_mod, ctx.mapping.alignment]
    decide
  · rw [sp]
    have eq : callSlot s + 8#64 = localBase s + 0#64 := by unfold callSlot localBase; bv_omega
    rw [eq]
    exact (ctx.table.load 0 (by decide) _ ⟨0, (by decide : 0 < 8), by simp⟩).1
  · rw [region]; exact fun q h => (m.granted q h).1
  · exact fun q h => w.writable q (inside q h)
  · rw [stack]; exact fun q h => (ctx.mapping.linkGranted q h).1
  · rw [region, link]; exact m.outside 1066 (by decide)
  · rw [link]; exact back.2

end Discv5.ENRDecode.X86_64
