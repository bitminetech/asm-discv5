import ImportedProofs.Discv5ENRDecode.RISCV64.ActionScript

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000



open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}


variable {value key : Record} {site n : Nat} {t : CPU}

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out mid : RegisterMachine}
  {src dst : Addr} {peers left right : List (Option (PeerWrite layout ram))}
  {p q : Plan}

variable {placement : CopyLayout} {slot i j : Nat} {mask : Addr} {a : Action}

theorem split_script {α : Type} (xs : List α) (a b : List Segment) (h : xs.length = ticks (a ++ b)) :
    ∃ l r, xs = l ++ r ∧ l.length = ticks a ∧ r.length = ticks b := by
  rw [ticks_append] at h
  exact split_ticks xs _ _ h

theorem single_parent (plan : Plan) : ticks [.parent plan] = plan.steps := by
  simp [ticks, Segment.steps]

theorem ScanHost.read_value (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (f : Frozen s u) (wire : Wire s u input)
    (fit : value.offset + value.length ≤ input.bytes.size)
    (first : Follows linked u p v) (kept : ScanKept u v)
    (ptr : v.reg 10 = payloadStart s input value) (args : LoadArgs linked site value.length v)
    (time : peers.length = ticks [.parent p, .load (payloadStart s input value) value.length]) :
    let t := loadResult v value.length
    ∃ final, ScanPath layout ram linked start s m peers
        [.parent p, .load (payloadStart s input value) value.length] final t ∧
      ScanKept u t ∧ t.pc = resumePC linked site ∧
      t.reg 10 = BitVec.ofNat 64 (portNumber input value) := by
  obtain ⟨l,r,rfl,hl,hr⟩ := split_ticks peers p.steps (7 * value.length + 4)
    (by simpa [ticks, Segment.steps] using time)
  obtain ⟨middle, startPath⟩ := first.scan env.platform here hl
  have grants := env.load startPath.live (f.same kept.mem) args ptr fit
  obtain ⟨final, run, live, result⟩ := load_schedule args grants env.platform startPath.live hr
  have second : ScanPath layout ram linked start s middle r
      [.load (payloadStart s input value) value.length] final (loadResult v value.length) := by
    rw [← ptr]; exact ⟨.load hr startPath.live.view run, live⟩
  refine ⟨_, startPath.append second, kept.trans args.kept, args.shape.1, ?_⟩
  have bytes := (wire.keep kept.mem).loaded layout fit
  rw [ptr, payloadStart, bytes] at result
  change (loadResult v value.length).reg 10 = BitVec.ofNat 64 (portNumber input value)
  change ((loadResult v value.length).reg 10).toNat = portNumber input value at result
  rw [← result, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end Discv5.ENRDecode.RISCV64
