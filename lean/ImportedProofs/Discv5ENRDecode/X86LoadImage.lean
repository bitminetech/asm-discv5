import ImportedProofs.Discv5ENRDecode.X86Prefix
import Equal.Discv5LoadBEX86_64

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
open Discv5.LoadBE.X86_64 (ImageLoaded memoryImage byteImage)
open Discv5.Bucket.X86_64 (offset_in)

def loadImage := [byteImage.toArray]
def loadBase (base : Val) := base + BitVec.ofInt 64 (-816)
def loadCode (base : Val) : Region := ⟨loadBase base, 26⟩

def loadGrants (a : Authority) : Discv5.LoadBE.X86_64.Authority where
  executable := a.executable
  readable := a.readable

theorem load_loaded {base : Val} {s : Cpu}
    (image : loaded loadImage base s) : ImageLoaded base s.mem := by
  unfold ImageLoaded memoryImage
  apply List.ext_getElem
  · simp
  · intro i _ fit
    rw [List.getElem_map, List.getElem_range]
    have same := image i fit
    change UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 i)) = byteImage[i]! at same
    exact same.trans (getElem!_pos byteImage i fit)

structure LoadMapping (base : Val) (layout : LinkLayout) (a : Authority) (s : Cpu) : Prop where
  code : loaded loadImage (loadBase base) s
  valid : (loadCode base).Valid
  granted : ∀ p, (loadCode base).Contains p → a.executable p ∧ canonical p = true
  outside : ∀ i < 1178, ¬ (loadCode base).Contains (base + BitVec.ofNat 64 i)
  preserved : ∀ i < 26, PreservedAddress s (loadBase base + BitVec.ofNat 64 i)
  apart : ∀ i < 26, OutsideParse base layout s (loadBase base + BitVec.ofNat 64 i)

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu} {extent off : Nat}
  {wire : ByteArray} {events : List Discv5.Zero.X86_64.Observation}
  {len : 0 < wire.size ∧ wire.size ≤ 300} {trace : List Rlp.Baseline.Event}

theorem LoadMapping.authority (m : LoadMapping base layout a s) (h : ClearRights base layout a s) :
    Crypto.X86_64.Linked.CodeAuthority loadImage (loadBase base) a := by
  refine ⟨?_, h.code.separate⟩
  intro i fit
  exact (m.granted _ (offset_in m.valid fit)).symm

theorem Parsed.load_image (p : Parsed base layout a s t u extent off wire len trace)
    (run : Cleared base layout a s t events) (h : ParseMapping base layout a s extent off wire)
    (m : LoadMapping base layout a s) : loaded loadImage (loadBase base) u := by
  intro i inside
  obtain ⟨out, link, save, _⟩ := m.preserved i inside
  have same := (p.keeps run h _ (m.apart i inside)).trans
    (run.initial h.toClearRights _ out link save)
  exact (congrArg UInt8.ofBitVec same).trans (m.code i inside)

inductive IsLoad : Edge → Prop where
  | sequence : IsLoad .sequence
  | udp : IsLoad .udp
  | udp6 : IsLoad .udp6

variable {e : Edge}

theorem IsLoad.target (k : IsLoad e) (base : Val) (layout : LinkLayout) :
    base + BitVec.ofInt 64 (e.destinationOffset layout) = loadBase base := by
  cases k <;> rfl

theorem IsLoad.fits (k : IsLoad e) : e.offset + 5 < 1178 := by cases k <;> decide

end Discv5.ENRDecode.X86_64
