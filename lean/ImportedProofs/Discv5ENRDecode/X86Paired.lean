import ImportedProofs.Discv5ENRDecode.X86ObservedPath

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
open Crypto.X86_64 (Event)
open Discv5.Hash.X86_64 (allEvents)

variable {base sha keccak : Val} {layout : LinkLayout} {sw kw : UInt32}
  {a b pointAuth verifyAuth : Authority} {s t u v w x y z : Cpu} {extent off : Nat}
  {wire : ByteArray} {rows : Array Record} {one two : List Event} {fuel : Nat}
  {e : Edge} {n : Nat}

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000


/-- Two serial runs with one common list of all architectural observations. -/
def Paired (base : Val) (layout : LinkLayout) (a pointAuth verifyAuth : Authority)
    (sha keccak : Val) (sw kw : UInt32) (s v : Cpu) (extent off : Nat) (wire : ByteArray)
    (t u w x : Cpu) : Prop :=
  ∃ obs, Execution base layout a pointAuth verifyAuth sha keccak sw kw s extent off wire t obs u ∧
    Execution base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire w obs x

def CommonReturn (base : Val) (layout : LinkLayout) (a pointAuth verifyAuth : Authority)
    (sha keccak : Val) (sw kw : UInt32) (s v : Cpu) (extent off : Nat) (wire : ByteArray)
    (t w : Cpu) : Prop :=
  ∃ u x, Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x ∧
    u.rip = returnPC s ∧ x.rip = returnPC v

theorem Paired.trans (left : Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x)
    (right : Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire u y x z) :
    Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t y w z := by
  obtain ⟨_, l, r⟩ := left
  obtain ⟨_, l', r'⟩ := right
  exact ⟨_, .trans l l', .trans r r'⟩

theorem Paired.finish (head : Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x)
    (last : CommonReturn base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire u x) :
    CommonReturn base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t w := by
  obtain ⟨y, z, same, left, right⟩ := last
  exact ⟨y, z, head.trans same, left, right⟩

theorem Paired.parent (l : LinkedReplay (family base layout) a t one u)
    (r : LinkedReplay (family base layout) a w two x) (eq : one = two) :
    Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x := by
  subst two
  exact ⟨_, .parent l, .parent r⟩

theorem Paired.scan {left right : List ScanEvent}
    (l : ScanPath base layout a t u fuel left) (r : ScanPath base layout a w x fuel right)
    (eq : left = right) : Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x := by
  subst right
  exact ⟨_, l.observe.1, r.observe.1⟩

theorem Paired.copy {src dst src' dst' : Val} {left right : List Discv5.Copy.X86_64.Observation}
    (l : Copied base layout a e t u src dst n left) (r : Copied base layout a e w x src' dst' n right)
    (eq : seenCopy layout e t left = seenCopy layout e w right) :
    Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x := by
  refine ⟨_, .copy l, ?_⟩
  have path : Execution base layout a pointAuth verifyAuth sha keccak sw kw v extent off wire w
      ((seenCopy layout e w right).map ScanEvent.observe) x := by
    simp only [seenCopy, List.map_append, List.map_map]
    exact .copy r
  rw [← eq] at path
  simp only [seenCopy, List.map_append, List.map_map] at path
  exact path

end Discv5.ENRDecode.X86_64
