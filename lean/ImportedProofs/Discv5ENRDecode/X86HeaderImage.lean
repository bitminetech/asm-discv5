import ImportedProofs.Discv5ENRDecode.X86ContentFrame
import Equal.Discv5RLPHeaderX86_64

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

open Discv5.Baseline (Region)
open Discv5.RLPHeader.X86_64 (ImageLoaded memoryImage byteImage)
open Discv5.Bucket.X86_64 (offset_in)

def headerImage := [byteImage.toArray]
def headerBase (base : Val) := base + BitVec.ofInt 64 (-752)
def headerCode (base : Val) : Region := ⟨headerBase base, 70⟩

def headerGrants (a : Authority) : Discv5.RLPHeader.X86_64.Authority where
  executable := a.executable
  readable := a.readable
  writable := a.writable

theorem header_loaded {base : Val} {s : Cpu}
    (image : loaded headerImage base s) : ImageLoaded base s.mem := by
  unfold ImageLoaded memoryImage
  apply List.ext_getElem
  · simp
  · intro i _ fit
    rw [List.getElem_map, List.getElem_range]
    have same := image i fit
    change UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 i)) = byteImage[i]! at same
    exact same.trans (getElem!_pos byteImage i fit)

structure HeaderMapping (base : Val) (layout : LinkLayout) (a : Authority) (s : Cpu) : Prop where
  code : loaded headerImage (headerBase base) s
  valid : (headerCode base).Valid
  work : (headerCode base).Disjoint (workspace s)
  granted : ∀ p, (headerCode base).Contains p → a.executable p ∧ canonical p = true
  outside : ∀ i < 1178, ¬ (headerCode base).Contains (base + BitVec.ofNat 64 i)
  preserved : ∀ i < 70, PreservedAddress s (headerBase base + BitVec.ofNat 64 i)
  apart : ∀ i < 70, OutsideParse base layout s (headerBase base + BitVec.ofNat 64 i)

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu} {extent off : Nat}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}

theorem HeaderMapping.authority (m : HeaderMapping base layout a s) (h : ClearRights base layout a s) :
    Crypto.X86_64.Linked.CodeAuthority headerImage (headerBase base) a := by
  refine ⟨?_, h.code.separate⟩
  intro i fit
  exact (m.granted _ (offset_in m.valid fit)).symm

theorem Parsed.header_image (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) (h : ParseMapping base layout a s extent off wire)
    (m : HeaderMapping base layout a s) : loaded headerImage (headerBase base) u := by
  intro i inside
  obtain ⟨out, link, save, _⟩ := m.preserved i inside
  have same := (p.keeps run h _ (m.apart i inside)).trans
    (run.initial h.toClearRights _ out link save)
  exact (congrArg UInt8.ofBitVec same).trans (m.code i inside)

end Discv5.ENRDecode.X86_64
