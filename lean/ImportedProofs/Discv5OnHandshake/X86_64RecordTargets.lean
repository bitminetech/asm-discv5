import ImportedProofs.Discv5OnHandshake.X86_64SignatureReturn

namespace Discv5.ENRDecode.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch loaded)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)

set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

variable {base : Val} {layout : LinkLayout} {s t u v : Cpu} {a b : Authority}
  {xs ys : List Event} {n m : Nat}

open private Discv5.Imported.Secp256k1Decompress.X86_64.decode_bound from ImportedProofs.Secp256k1Decompress.X86_64.FirstReturn

/-- A wrapper fetch and a transfer to a linked routine have disjoint PCs. -/
theorem wrapper_range {op : Instr}
    (found : fetch decodeChunk (chunks layout) base s = some op) :
    (s.rip - base).toNat < 1178 := by
  change (do
    let i ← Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks layout) (s.rip - base).toNat
    decodeChunk (Crypto.Keccak256.fetchBytes (fun p => UInt8.ofBitVec (s.mem.read p)) s.rip i.len)) =
      some op at found
  obtain ⟨_,atSite,_⟩ := Option.bind_eq_some_iff.mp found
  have fit := Discv5.Imported.Secp256k1Decompress.X86_64.decode_bound atSite
  rwa [size_eq] at fit

def prefixCopy (s : Cpu) : Bool :=
  s.mem.read s.rip == 0x48#8 && s.mem.read (s.rip + 1#64) == 0x89#8 &&
    s.mem.read (s.rip + 2#64) == 0xd1#8

theorem is_move {g} (h : Discv5.Copy.X86_64.Entry g s) : prefixCopy s = true := by
  have eq := h.loaded
  change Discv5.Copy.X86_64.memoryImage _ _ = _ at eq
  have head := congrArg (fun z : List UInt8 => (z[0]!, z[1]!, z[2]!)) eq
  change (UInt8.ofBitVec (s.mem.read (s.rip + 0#64)),UInt8.ofBitVec (s.mem.read (s.rip + 1#64)),
    UInt8.ofBitVec (s.mem.read (s.rip + 2#64))) = (0x48,0x89,0xd1) at head
  rw [BitVec.add_zero] at head
  obtain ⟨r,t,u⟩ := (Prod.mk.inj head).imp_right Prod.mk.inj
  unfold prefixCopy
  rw [show s.mem.read s.rip = 0x48#8 from congrArg UInt8.toBitVec r,
      show s.mem.read (s.rip + 1#64) = 0x89#8 from congrArg UInt8.toBitVec t,
      show s.mem.read (s.rip + 2#64) = 0xd1#8 from congrArg UInt8.toBitVec u]
  rfl

theorem clear_prefix {g} (h : Discv5.Zero.X86_64.Entry g s) : prefixCopy s = false := by
  have eq := congrArg (fun z : List UInt8 => z[2]!.toBitVec) h.loaded
  change s.mem.read (s.rip + 2#64) = 0xf1#8 at eq
  simp [prefixCopy,eq]

theorem header_prefix {g} (h : Discv5.RLPHeader.X86_64.Entry g s) : prefixCopy s = false := by
  have eq := congrArg (fun z : List UInt8 => z[1]!.toBitVec) h.loaded
  change s.mem.read (s.rip + 1#64) = 0x83#8 at eq
  simp [prefixCopy,eq]

theorem load_prefix {g} (h : Discv5.LoadBE.X86_64.Entry g s n) : prefixCopy s = false := by
  have eq := congrArg (fun z : List UInt8 => z[0]!.toBitVec) h.loaded
  change s.mem.read (s.rip + 0#64) = 0x31#8 at eq
  rw [BitVec.add_zero] at eq
  simp [prefixCopy,eq]

theorem starts_push (h : s.mem.read s.rip = 0x53#8) : prefixCopy s = false := by
  simp [prefixCopy,h]

theorem hash_prefix {sha keccak sw kw}
    (h : Discv5.Hash.X86_64.Entry base sha keccak sw kw s n a) : prefixCopy s = false := by
  have eq := (congrArg (fun z : Array UInt8 => z[0]?) h.wrapper).trans
    (Discv5.Hash.X86_64.image_before_calls sw kw 0 (by decide))
  rw [← h.ip] at eq
  change (Discv5.Hash.X86_64.readImage _ _)[0]? = some 0x53 at eq
  simp only [Discv5.Hash.X86_64.readImage,List.getElem?_toArray,List.getElem?_map,
    List.getElem?_range, show 0 < Discv5.Hash.X86_64.extent by decide,
    Option.map_some,BitVec.add_zero,Option.some.injEq] at eq
  exact starts_push (congrArg UInt8.toBitVec eq)

theorem point_prefix (h : PointRun base a s t xs) : prefixCopy s = false := by
  apply starts_push
  have eq := congrArg UInt8.toBitVec (h.entry.code .decompress 0 (by exact Nat.zero_lt_succ _))
  change s.mem.read (s.rip + 0#64) = 0x53#8 at eq
  rwa [BitVec.add_zero] at eq

theorem verify_prefix (h : VerifyRun base a s t xs) : prefixCopy s = false := by
  apply starts_push
  have eq := congrArg UInt8.toBitVec (h.entry.code .verify 0 (by exact Nat.zero_lt_succ _))
  change s.mem.read (s.rip + 0#64) = 0x53#8 at eq
  rwa [BitVec.add_zero] at eq

theorem parser_prefix {c p} (h : Rlp.X86_64.EntryState c p s)
    (pc : s.rip = p.code.base) : prefixCopy s = false := by
  have eq := h.loaded ⟨0,1⟩ (by exact List.mem_cons_self)
  rw [← pc] at eq
  apply starts_push
  have e := congrArg (fun z : Array UInt8 => z[0]!.toBitVec) eq
  change s.mem.read (s.rip + 0#64 + 0#64) = 0x53#8 at e
  simpa only [BitVec.add_zero] using e

end Discv5.ENRDecode.X86_64
