import ImportedProofs.Discv5ENRDecode.RISCV64.ScanLoad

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

structure SentField (linked : LinkedImage) (s : CPU) (input : ByteList) (rows : Array Record)
    (u t : CPU) (site : Nat) (src dst : Addr) (n : Nat) : Prop where
  reading : Reading linked s input rows t
  reads : Readable t.mem (outputBuffer s)
  outside : WritesOutput s u t
  indices : Indices u t
  pc : t.pc = resumePC linked site
  fields : t.reg 26#5 = u.reg 26#5
  mem : t.mem = moved u.mem src dst n

theorem ScanHost.copy_value (env : ScanHost layout ram linked start s input size placement)
    (here : Live layout ram start s m u) (f : Frozen s u) (reads : Readable u.mem (outputBuffer s))
    (fit : j + n ≤ input.bytes.size) (space : slot + n ≤ 3208)
    (first : Follows linked u p v) (r : Reading linked s input rows v)
    (kept : ScanKept u v) (args : MoveArgs linked site (wireAddr s input j) (fieldPtr s slot) n v)
    (time : peers.length = ticks [.parent p, .move (wireAddr s input j) (fieldPtr s slot) n]) :
    ∃ final t, ScanPath layout ram linked start s m peers
        [.parent p, .move (wireAddr s input j) (fieldPtr s slot) n] final t ∧
      SentField linked s input rows u t site (wireAddr s input j) (fieldPtr s slot) n := by
  obtain ⟨l,rp,rfl,hl,hr⟩ := split_ticks peers p.steps (7 * n + 2)
    (by simpa [ticks, Segment.steps] using time)
  obtain ⟨middle, startPath⟩ := first.scan env.platform here hl
  have grants := env.move startPath.live (f.same kept.mem) args fit space
  obtain ⟨final, t, run, live, e⟩ := move_schedule args grants env.platform startPath.live hr
  have second : ScanPath layout ram linked start s middle rp
      [.move (wireAddr s input j) (fieldPtr s slot) n] final t := ⟨.move hr run, live⟩
  obtain ⟨reading, effect, access⟩ := r.after_move e env.buffers env.enough space
    (by rw [kept.mem]; exact reads) env.entry
  exact ⟨_, _, startPath.append second, reading, access,
    fun a h => (effect a h).trans (by rw [kept.mem]), kept.indices.trans e.indices, e.pc,
    (e.kept 26 (by decide) (by decide) (by decide) (by decide)).trans kept.fields,
    by rw [e.mem, kept.mem]⟩

end Discv5.ENRDecode.RISCV64
