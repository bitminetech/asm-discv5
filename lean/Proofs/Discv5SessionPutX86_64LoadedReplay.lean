import Proofs.Discv5SessionPutX86_64Prefixes
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000

def Images (base : Address) (s : Cpu) : Prop :=
  ImageLoaded base s.mem ∧
  Discv5.SessionFind.X86_64.ImageLoaded (findTarget base) s.mem ∧
  Discv5.Model.ByteEqual.X86_64.ImageLoaded (equalTarget base) s.mem ∧
  Discv5.Copy.X86_64.ImageLoaded (copyTarget base) s.mem

theorem Replay.classify_of_images {base stop : Address} {s t : Cpu} {events : List Access}
    (run : Replay base stop s events t)
    (images : ∀ u prior, Replay base stop s prior u → prior.length < events.length → Images base u) :
    ClassifiedReplay base stop s events t := by
  induction run with
  | done => exact .done _
  | @next u v i tail live away fetched rest ih =>
    have loaded := images u [] (.done _) (by simp)
    have classified := fetched_classified loaded.1 loaded.2.1 loaded.2.2.1 fetched
    apply ClassifiedReplay.next live away fetched classified
    apply ih
    intro z prior after bound
    have initial : Replay base stop u [observe u i] (step i u) :=
      .next live away fetched (.done _)
    have pathRun : Replay base stop u (observe u i :: prior) z := by
      simpa using initial.append after
    exact images z _ pathRun (by simp; omega)

theorem Replay.ambient_of_images {base stop : Address} {s t : Cpu} {events : List Access}
    (run : Replay base stop s events t) (clear : s.flags.df = false)
    (images : ∀ u prior, Replay base stop s prior u → prior.length < events.length → Images base u) :
    Ambient t = Ambient s :=
  (run.classify_of_images images).ambient clear

end Discv5.SessionPut.X86_64
