import ImportedProofs.Discv5ENRDecode.X86NodeFrame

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

open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModPow.X86_64 (Readable Writable read_limbs_of_agreement read_word_of_agreement)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Discv5.Imported.Secp256k1LiftX (prime sqrtExponent)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {p : Val} {extent : Nat}

open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.Baseline (CallAccess)

open Discv5.Hash.X86_64 (wrapperBytes shaBytes keccakBytes originalInput writableStack digestOutput callerLink)
variable {sha keccak ptr dst : Val} {sw kw : UInt32} {n : Nat} {child : Authority} {trace : List Event}

open EthLib.Networking.Enr (Enr)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (memoryBytes32)
variable {record : Enr} {key : ByteArray} {initial : Mem} {capacity : Nat} {bytes : List UInt8}

theorem RequiredRecord.invalid_point (r : RequiredRecord wire rows record key)
    (enough : 10240 ≤ capacity) (bad : decompressKey key.data.toList = none) :
    reference capacity wire = .invalidRecord := by
  unfold reference referenceUsing
  rw [if_neg (Nat.not_lt.mpr enough), r.decoded]
  change (match checkV4 record with
    | none => Outcome.invalidRecord | some value => Outcome.checked value) = .invalidRecord
  suffices rejected : checkV4 record = none by rw [rejected]
  unfold checkV4 checkV4Using
  split
  · rfl
  · simp only [r.identity, ne_eq, not_true_eq_false, if_false, r.publicKey, r.length, bind, Option.bind]
    rw [bad]

structure PointContext (base : Val) (layout : LinkLayout) (a child : Authority)
    (s : Cpu) (off : Nat) (wire : ByteArray) : Prop where
  placement : PointPlacement (pointBase base layout) s child
  code : PointAuthority (pointBase base layout) a
  external : ¬(pointRegion (pointBase base layout)).Contains (base + 959#64)
  safe : PreservesScan (pointScope (pointBase base layout) s) s off wire
  write : ∀ q, (pointScope (pointBase base layout) s).exclusive q → a.writable q

theorem PointContext.apart (h : PointContext base layout a child s off wire) :
    (pointLink s).Disjoint (pointOutput s) :=
  fun q pair => h.placement.separate q (.inr pair.2) (.inr (.inr pair.1))

structure PointStep (base : Val) (layout : LinkLayout) (a child : Authority)
    (s t u : Cpu) (key : ByteArray) (trace : List Event) : Prop where
  call : PointCall base layout a child s t u key trace
  branch : LinkedReplay (family base layout) a u (parentTrace Block.at959.ops u) (pointTest u)

theorem ScanResult.point (res : ScanResult s t off wire rows initial record key)
    (r : ScanState s t a off wire rows) (ctx : ScanContext base layout a s extent off wire)
    (img : ScanImages base layout t) (pc : t.rip = base + 929#64)
    (h : PointContext base layout a child s off wire) (resident : PointImage (pointBase base layout) t)
    (enough : 10240 ≤ capacity) :
    ∃ u trace, PointStep base layout a child s t u key trace ∧
      Stable a t (pointTest u) ∧ ScanState s (pointTest u) a off wire rows ∧
      Unchanged (pointSetup t).mem (pointTest u).mem (outputBase s) 3208 ∧
      (((pointTest u).rip = base + 1158#64 ∧ reference capacity wire = .invalidRecord ∧
           decompressKey key.data.toList = none) ∨
        ((pointTest u).rip = base + 968#64 ∧ ∃ bytes, decompressKey key.data.toList = some bytes ∧
          readOctets (pointTest u).mem (pointPtr s) 64 = bytes)) := by
  obtain ⟨u, trace, call⟩ := r.point_call ctx img pc h.placement h.code resident h.external res.key
  obtain ⟨state, keep⟩ := call.preserves r ctx img pc h.safe
  have stable := call.stable h.write
  obtain ⟨test, after, next⟩ := call.test state ctx (stable.scan ctx img)
  refine ⟨u, trace, ⟨call, test⟩, stable.trans test.keeps_unwritable, after, keep, ?_⟩
  cases outcome : decompressKey key.data.toList with
  | none =>
    rw [outcome] at next
    exact .inl ⟨next, res.required.invalid_point enough outcome, rfl⟩
  | some data =>
    rw [outcome] at next
    exact .inr ⟨next, data, rfl, point_payload (u := u) call outcome⟩

end Discv5.ENRDecode.X86_64
